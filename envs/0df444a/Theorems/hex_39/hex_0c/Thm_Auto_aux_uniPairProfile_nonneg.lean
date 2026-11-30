-- Prove2me | Theorems.hex_39.hex_0c.Thm_Auto_aux_uniPairProfile_nonneg
-- name    : Auto.aux_uniPairProfile_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:27.637267+00:00
-- url     : https://prove2.me/theorems/390c4f0b-4f7f-46a5-934e-2034f083766f
-- title:
--   Auto: aux uni Pair Profile nonneg
-- statement:
--   The Auto construction uses the aux uni Pair Profile nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L340-L343
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L340-L343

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

theorem Auto.aux_uniPairProfile_nonneg (x : ℝ) : 0 ≤ aux_uniPairProfile x := by sorry
