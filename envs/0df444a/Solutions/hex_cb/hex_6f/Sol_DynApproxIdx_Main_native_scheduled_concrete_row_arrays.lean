-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_concrete_row_arrays
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T03:26:10.972164+00:00
-- url     : https://prove2.me/submissions/d6d7290b-8bfe-4f57-bf9d-25189511a2bc

import Definitions.hex_01.hex_69.Def_DynApproxIdx_Main_NativeScheduledConcreteRowArrays
import Theorems.hex_f2.hex_cc.Thm_DynApproxIdx_Main_native_concrete_published_common_vocabulary
import Theorems.hex_22.hex_98.Thm_DynApproxIdx_Main_native_identify_measured_edit_layer

open DynApproxIdx.Main
open NativeScheduledConcreteRowArrays NativeConcretePublishedCommonVocabulary NativeConcretePlanPatchRows
open NativeParsePatchSchedule NativeExecuteEditLayer NativeReplacementTree
open NativeEditLayerMeaning NativeFaithfulExtend

theorem solution : NativeScheduledConcreteRowArrays.Spec := by
  intro bits H ops trees initial decs p Lmid Lnew so sn wo wn root c z baseOld baseNew
    hdec hbaseOld hbaseNew hPlans
  let oldRows : ℕ → List NativeReplacementTree.Row := fun j =>
    if j = 0 then baseOld else NativeConcretePlanPatchRows.oldRows (p (j-1))
  let newRows : ℕ → List NativeReplacementTree.Row := fun j =>
    if j = 0 then baseNew else NativeConcretePlanPatchRows.newRows (p (j-1))
  have hRows : ∀ j, j < H →
      (oldRows j).map (fun r => decs j r.2) =
        (NativeParsePatchSchedule.patchAt ops trees initial j).old ∧
      (newRows j).map (fun r => decs j r.2) =
        (NativeParsePatchSchedule.patchAt ops trees initial j).new := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simpa [oldRows, newRows] using ⟨hbaseOld, hbaseNew⟩
    · let k := j-1
      have hkj : k+1=j := by dsimp [k]; omega
      have hk : k+1 < H := by omega
      rcases hPlans k hk with ⟨hop, htree, haligned, hemitted⟩
      have hmeaning := native_identify_measured_edit_layer (p k)
        (NativeParsePatchSchedule.patchAt ops trees initial k) haligned
      have hpatch : (p k).patch = NativeParsePatchSchedule.patchAt ops trees initial (k+1) := by
        simpa [NativeParsePatchSchedule.patchAt, hop, htree] using hmeaning.1
      have hcommon := native_concrete_published_common_vocabulary (p k) (so k) (sn k)
        (wo k) (wn k) (root k) (Lmid k) (Lnew k) (c k) (z k) hemitted
      rw [hpatch] at hcommon
      have hvocab := hdec k hk
      have hold : (NativeConcretePlanPatchRows.oldRows (p k)).map (fun r => decs j r.2) =
          (NativeParsePatchSchedule.patchAt ops trees initial j).old := by
        simpa [← hkj, hvocab] using hcommon.1
      have hnew : (NativeConcretePlanPatchRows.newRows (p k)).map (fun r => decs j r.2) =
          (NativeParsePatchSchedule.patchAt ops trees initial j).new := by
        simpa [← hkj, hvocab] using hcommon.2
      constructor
      · simpa [oldRows, hj0, k, hkj] using hold
      · simpa [newRows, hj0, k, hkj] using hnew
  exact ⟨oldRows, newRows, hRows⟩
