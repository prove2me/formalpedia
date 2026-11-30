-- Prove2me | Theorems.hex_3a.hex_13.Thm_Auto_aux_uniPairAReal_smooth
-- name    : Auto.aux_uniPairAReal_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:58.761054+00:00
-- url     : https://prove2.me/theorems/3a133cc7-91dd-4c47-bd16-9c3d26e3a5b4
-- title:
--   Auto: aux uni Pair AReal smooth
-- statement:
--   The Auto construction uses the aux uni Pair AReal smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L494-L495
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L494-L495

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

theorem Auto.aux_uniPairAReal_smooth : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairAReal := by sorry
