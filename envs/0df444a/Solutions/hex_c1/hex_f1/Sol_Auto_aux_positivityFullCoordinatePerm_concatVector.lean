-- Prove2me | solution 1 for Auto.aux_positivityFullCoordinatePerm_concatVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:26:10.578636+00:00
-- url     : https://prove2.me/submissions/8f4d4367-db6c-40ee-b110-259458c20253

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_5a.hex_1b.Thm_Auto_aux_positivityCoordinatePerm_apply_index
public import Theorems.hex_e2.hex_45.Thm_Auto_aux_positivityFullIndexPerm_apply_concatIndex
public import Theorems.hex_63.hex_a1.Thm_Auto_aux_positivityFullCoordinatePerm_apply_index
public import Theorems.hex_42.hex_6f.Thm_Auto_aux_positivityConcatVector_apply_inl
public import Theorems.hex_ee.hex_9f.Thm_Auto_aux_positivityConcatVector_apply_inr

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (c : RealVector (k + 1))
    (t : RealVector (n - (k + 1))) :
    aux_positivityFullCoordinatePerm n k hkn i (concatVector n (k + 1) hkn c t) =
      concatVector n (k + 1) hkn (aux_positivityCoordinatePerm k i c) t := by
  funext q
  obtain ⟨j, rfl⟩ := (aux_positivityFullIndexPerm n k hkn i).surjective q
  obtain ⟨s, rfl⟩ := (aux_concatIndexEquiv n (k + 1) hkn).surjective j
  rw [aux_positivityFullCoordinatePerm_apply_index,
    aux_positivityFullIndexPerm_apply_concatIndex]
  rcases s with s | s
  · rw [aux_positivityConcatVector_apply_inl]
    change c s = concatVector n (k + 1) hkn (aux_positivityCoordinatePerm k i c) t
      (aux_concatIndexEquiv n (k + 1) hkn (Sum.inl (aux_positivityIndexPerm k i s)))
    rw [aux_positivityConcatVector_apply_inl]
    exact (aux_positivityCoordinatePerm_apply_index k i c s).symm
  · rw [aux_positivityConcatVector_apply_inr]
    change t s = concatVector n (k + 1) hkn (aux_positivityCoordinatePerm k i c) t
      (aux_concatIndexEquiv n (k + 1) hkn (Sum.inr s))
    rw [aux_positivityConcatVector_apply_inr]
end Auto
