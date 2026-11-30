-- Prove2me | solution 1 for Auto.aux_positivityConcatVector_apply_inr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:12:33.039972+00:00
-- url     : https://prove2.me/submissions/384a72bb-271c-431b-a9b5-c6f269646384

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n m : ℕ) (hmn : m ≤ n)
    (c : RealVector m) (t : RealVector (n - m)) (s : Fin (n - m)) :
    concatVector n m hmn c t (aux_concatIndexEquiv n m hmn (Sum.inr s)) = t s := by
  have hE : aux_concatIndexEquiv n m hmn (Sum.inr s) = ⟨m + s.1, by omega⟩ := by
    apply Fin.ext
    simp [aux_concatIndexEquiv]
  rw [hE]
  simp [concatVector]
end Auto
