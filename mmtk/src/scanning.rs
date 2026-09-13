use crate::gc_work::*;
use crate::Slot;
use crate::{NewBuffer, OpenJDKSlot, UPCALLS};
use crate::{OpenJDK, SlotsClosure};
use mmtk::memory_manager;
use mmtk::scheduler::RootKind;
use mmtk::util::opaque_pointer::*;
use mmtk::util::{Address, ObjectReference};
use mmtk::vm::ObjectKind;
use mmtk::vm::{RootsWorkFactory, Scanning, SlotVisitor};
use mmtk::Mutator;
use mmtk::MutatorContext;

pub struct VMScanning {}

#[allow(unused)]
pub(crate) const WORK_PACKET_CAPACITY: usize = mmtk::scheduler::EDGES_WORK_BUFFER_SIZE;

extern "C" fn report_slots_and_renew_buffer<S: Slot, F: RootsWorkFactory<S>>(
    ptr: *mut Address,
    length: usize,
    capacity: usize,
    factory_ptr: *mut libc::c_void,
) -> NewBuffer {
    if !ptr.is_null() {
        // Note: Currently OpenJDKSlot has the same layout as Address.  If the layout changes, we
        // should fix the Rust-to-C interface.
        let buf = unsafe { Vec::<S>::from_raw_parts(ptr as _, length, capacity) };
        let factory: &mut F = unsafe { &mut *(factory_ptr as *mut F) };
        factory.create_process_roots_work(buf, RootKind::Strong);
    }
    let (ptr, _, capacity) = {
        // TODO: Use Vec::into_raw_parts() when the method is available.
        use std::mem::ManuallyDrop;
        let new_vec = Vec::with_capacity(F::BUFFER_SIZE);
        let mut me = ManuallyDrop::new(new_vec);
        (me.as_mut_ptr(), me.len(), me.capacity())
    };
    NewBuffer { ptr, capacity }
}

pub(crate) fn to_slots_closure<S: Slot, F: RootsWorkFactory<S>>(factory: &mut F) -> SlotsClosure {
    SlotsClosure {
        func: report_slots_and_renew_buffer::<S, F>,
        data: factory as *mut F as *mut libc::c_void,
    }
}

impl<const COMPRESSED: bool> Scanning<OpenJDK<COMPRESSED>> for VMScanning {
    fn scan_object(
        tls: VMWorkerThread,
        object: ObjectReference,
        slot_visitor: &mut impl SlotVisitor<OpenJDKSlot<COMPRESSED>>,
    ) {
        crate::object_scanning::scan_object::<COMPRESSED>(object, slot_visitor, tls);
    }

    fn scan_object_with_klass(
        tls: VMWorkerThread,
        object: ObjectReference,
        slot_visitor: &mut impl SlotVisitor<OpenJDKSlot<COMPRESSED>>,
        klass: Address,
    ) {
        crate::object_scanning::scan_object_with_klass::<COMPRESSED>(
            object,
            slot_visitor,
            tls,
            klass,
        );
    }

    fn obj_array_data(o: ObjectReference) -> crate::OpenJDKSlotRange<COMPRESSED> {
        crate::object_scanning::obj_array_data::<COMPRESSED>(unsafe { std::mem::transmute(o) })
    }

    fn is_obj_array(o: ObjectReference) -> bool {
        crate::object_scanning::is_obj_array::<COMPRESSED>(unsafe { std::mem::transmute(o) })
    }

    fn is_val_array(o: ObjectReference) -> bool {
        crate::object_scanning::is_val_array::<COMPRESSED>(unsafe { std::mem::transmute(o) })
    }

    fn get_obj_kind(o: ObjectReference) -> ObjectKind {
        crate::object_scanning::get_obj_kind::<COMPRESSED>(unsafe { std::mem::transmute(o) })
    }

    fn notify_initial_thread_scan_complete(_partial_scan: bool, _tls: VMWorkerThread) {
        // unimplemented!()
        // TODO
    }

    fn scan_roots_in_mutator_thread(
        _tls: VMWorkerThread,
        mutator: &'static mut Mutator<OpenJDK<COMPRESSED>>,
        mut factory: impl RootsWorkFactory<OpenJDKSlot<COMPRESSED>>,
    ) {
        let tls = mutator.get_tls();
        unsafe {
            ((*UPCALLS).scan_roots_in_mutator_thread)(to_slots_closure(&mut factory), tls);
        }
    }

    fn scan_multiple_thread_root(
        _tls: VMWorkerThread,
        mutators: Vec<VMMutatorThread>,
        mut factory: impl RootsWorkFactory<<OpenJDK<COMPRESSED> as mmtk::vm::VMBinding>::VMSlot>,
    ) {
        let len = mutators.len();
        let ptr = mutators.as_ptr();
        unsafe {
            ((*UPCALLS).scan_multiple_thread_roots)(
                to_slots_closure(&mut factory),
                std::mem::transmute(ptr),
                len,
            );
        }
    }

    fn scan_vm_specific_roots(
        _tls: VMWorkerThread,
        factory: impl RootsWorkFactory<OpenJDKSlot<COMPRESSED>>,
    ) {
        let mut w = vec![
            Box::new(ScanUniverseRoots::new(factory.clone())) as _,
            Box::new(ScanJNIHandlesRoots::new(factory.clone())) as _,
            Box::new(ScanObjectSynchronizerRoots::new(factory.clone())) as _,
            Box::new(ScanManagementRoots::new(factory.clone())) as _,
            Box::new(ScanJvmtiExportRoots::new(factory.clone())) as _,
            Box::new(ScanAOTLoaderRoots::new(factory.clone())) as _,
            Box::new(ScanSystemDictionaryRoots::new(factory.clone())) as _,
            Box::new(ScanCodeCacheRoots::new(factory.clone())) as _,
            Box::new(ScanClassLoaderDataGraphRoots::new(factory.clone())) as _,
            Box::new(ScanVMThreadRoots::new(factory.clone())) as _,
        ];
        if crate::singleton::<COMPRESSED>()
            .get_plan()
            .requires_weak_root_scanning()
        {
            w.push(Box::new(ScanNewWeakHandleRoots::new(factory.clone())) as _);
        }
        let unloading_classes = crate::singleton::<COMPRESSED>()
            .get_plan()
            .current_gc_should_perform_class_unloading();
        // Generational plans move every surviving nursery object, but their nursery
        // GCs do not perform class unloading, so the branch below would never scan
        // the weak StringTable. `ScanNewWeakHandleRoots` does not cover it either --
        // `mmtk_register_new_weak_handle` has no callers, so NURSERY_WEAK_HANDLE_ROOTS
        // is always empty. That left interned strings promoted out of the nursery with
        // stale entries in the StringTable, crashing the VM in java_lang_String::equals.
        let generational = crate::singleton::<COMPRESSED>()
            .get_plan()
            .generational()
            .is_some();
        if unloading_classes || generational {
            w.push(Box::new(ScanWeakStringTableRoots::new(factory.clone())) as _);
        }
        if unloading_classes {
            w.push(Box::new(ScanWeakCodeCacheRoots::new(factory.clone())) as _);
        }
        memory_manager::add_work_packets(
            crate::singleton::<COMPRESSED>(),
            factory.roots_stage(),
            w,
        );
    }

    fn supports_return_barrier() -> bool {
        unimplemented!()
    }

    fn prepare_for_roots_re_scanning() {
        unsafe {
            ((*UPCALLS).prepare_for_roots_re_scanning)();
        }
    }
}
