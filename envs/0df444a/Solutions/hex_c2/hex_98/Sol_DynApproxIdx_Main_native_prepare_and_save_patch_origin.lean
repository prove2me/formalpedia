-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_and_save_patch_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:24:52.413141+00:00
-- url     : https://prove2.me/submissions/d3953642-d2ba-4ce0-b554-6d182e99064f

import Definitions.hex_e9.hex_7e.Def_DynApproxIdx_Main_NativePrepareEditPatchBuffers
import Theorems.hex_c4.hex_62.Thm_DynApproxIdx_Main_native_fixed_scale_dual_fringe_buffers
import Theorems.hex_76.hex_fd.Thm_DynApproxIdx_Main_native_load_serialized_patch_window
open DynBrooks DynApproxIdx.Main RangeTree.RAM FixedScaleController DirectoryParseRepair DualPatchFringes NativeEditFringes NativePatchWindowLoad
open NativeMeasuredSplice OrderedNameTable NativeRunBoundaries NativeNumericFormation NativePrepareEditPatchBuffers
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem edgeCount (e : Edge) : e.toList.length ≤ 1 := by cases e <;> simp

theorem solution : NativePrepareEditPatchBuffers.Spec := by
  intro op a D j H top U row x done dec name i bo bn before after w side s ready originFit
  let pre:=(sequence dec (form x)).take i
  let suf:=(sequence dec (form x)).drop (i+before.length)
  let l:=NativeEditFringes.left op name pre
  let r:=NativeEditFringes.right op name suf
  have actual:=native_fixed_scale_dual_fringe_buffers op a D j H top U row x done dec name i bo bn before after w side
  obtain ⟨k,u,kt,tr,ui,uo,rec,old,new,frame⟩:=actual.2.1 s ready
  let d:=u.put savedOrigin (u.mem 50)
  have keep (i:ℕ) (nr:i≠savedOrigin) : d.mem i=u.mem i := putEq _ _ _ _ nr
  have hlo : minSource D H ≤ top := ready.sourceFloor
  have dBase : 160 ≤ D := ready.directory
  have floor : 192 ≤ U := by
    have bound:=ready.sourceCapacity
    have eq:=ready.heapLimit
    unfold minSource at hlo
    omega
  have scratchLo : 192 ≤ scratch U := by unfold scratch;omega
  have adrFit : savedOrigin < a.R := by
    have h:=ready.extent
    change 155 < a.R
    omega
  have origin : u.mem 50=NativePrepareEditPatchBuffers.origin op x dec i := rec.2.2.2.2
  have record : Record op name pre suf d := by
    obtain ⟨a,b,c,e,h⟩:=rec
    exact ⟨(keep 48 (by decide)).trans a,(keep 49 (by decide)).trans b,(keep 62 (by decide)).trans c,(keep 63 (by decide)).trans e,(keep 50 (by decide)).trans h⟩
  have holdSpan (field mid : ℕ) (xs : List ℕ) (atField : field=oldSpan ∨ field=newSpan) (hi:scratch U+67 ≤ mid-3)
      (before : span u.mem field mid w side l r xs) : span d.mem field mid w side l r xs := by
    obtain ⟨left,right,lines⟩:=before
    have h : field≠savedOrigin ∧ field+1≠savedOrigin := by rcases atField with rfl|rfl <;> decide
    refine ⟨(keep _ h.1).trans left,(keep _ h.2).trans right,?_⟩
    intro i hi'
    have low := edgeCount l
    exact (keep _ (by change mid-3*l.toList.length+i≠155;omega)).trans (lines i hi')
  have sv := native_load_serialized_patch_window.2.2.1 a.R u adrFit (origin.trans_lt originFit)
  have coreRoom := actual.1
  refine ⟨⟨coreRoom,native_load_serialized_patch_window.2.2.2⟩,k+1,d,by unfold budget;omega,.seq tr sv,?_⟩
  refine ⟨ui,uo,record,by simpa [d,NatState.put] using origin,holdSpan _ _ _ (.inl rfl) ready.oldBeyond old,holdSpan _ _ _ (.inr rfl) ready.newBeyond new,?_⟩
  exact fun z h p=>(keep z p).trans (frame z h)
