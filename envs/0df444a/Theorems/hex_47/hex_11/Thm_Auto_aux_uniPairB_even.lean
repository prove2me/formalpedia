-- Prove2me | Theorems.hex_47.hex_11.Thm_Auto_aux_uniPairB_even
-- name    : Auto.aux_uniPairB_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:29.853219+00:00
-- url     : https://prove2.me/theorems/4711d6c7-238f-45d5-80ef-3e5efc35ff12
-- title:
--   Auto: aux uni Pair B even
-- statement:
--   The Auto construction uses the aux uni Pair B even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L591-L593
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L591-L593

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_uniPairB_even (x : ℝ) : aux_uniPairB (-x) = aux_uniPairB x := by sorry
