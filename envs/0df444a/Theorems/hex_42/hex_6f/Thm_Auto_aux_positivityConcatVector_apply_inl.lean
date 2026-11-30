-- Prove2me | Theorems.hex_42.hex_6f.Thm_Auto_aux_positivityConcatVector_apply_inl
-- name    : Auto.aux_positivityConcatVector_apply_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:29.197132+00:00
-- url     : https://prove2.me/theorems/426f3c82-8790-5903-a3d7-d261f1dcd91a
-- title:
--   Auto: aux positivity Concat Vector apply inl
-- statement:
--   Auxiliary evaluation of `concatVector` at a head index.  It keeps the proof of
--   the ambient permutation independent of implementation details of the index
--   equivalence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9500-L9507
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9500-L9507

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

theorem Auto.aux_positivityConcatVector_apply_inl (n m : ℕ) (hmn : m ≤ n)
    (c : RealVector m) (t : RealVector (n - m)) (s : Fin m) :
    concatVector n m hmn c t (aux_concatIndexEquiv n m hmn (Sum.inl s)) = c s := by sorry
