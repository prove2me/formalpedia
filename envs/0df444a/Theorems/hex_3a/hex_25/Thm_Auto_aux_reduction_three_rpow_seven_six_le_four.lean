-- Prove2me | Theorems.hex_3a.hex_25.Thm_Auto_aux_reduction_three_rpow_seven_six_le_four
-- name    : Auto.aux_reduction_three_rpow_seven_six_le_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:30:56.265391+00:00
-- url     : https://prove2.me/theorems/3a25db5f-9c39-52d7-948e-0be9f47cb946
-- title:
--   Auto: aux reduction three rpow seven six le four
-- statement:
--   The Auto construction uses the aux reduction three rpow seven six le four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1663-L1668
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L1663-L1668

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_three_rpow_seven_six_le_four :
    Real.rpow 3 (7 / 6 : ℝ) ≤ 4 := by sorry
