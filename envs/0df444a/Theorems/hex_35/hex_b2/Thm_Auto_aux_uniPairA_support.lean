-- Prove2me | Theorems.hex_35.hex_b2.Thm_Auto_aux_uniPairA_support
-- name    : Auto.aux_uniPairA_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:00.15112+00:00
-- url     : https://prove2.me/theorems/35b2e514-9144-5d06-a280-0f329cf0e9aa
-- title:
--   Auto: aux uni Pair A support
-- statement:
--   The Auto construction uses the aux uni Pair A support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L543-L555
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L543-L555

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

theorem Auto.aux_uniPairA_support : Function.support aux_uniPairA ⊆ Set.Icc (-1 : ℝ) 1 := by sorry
