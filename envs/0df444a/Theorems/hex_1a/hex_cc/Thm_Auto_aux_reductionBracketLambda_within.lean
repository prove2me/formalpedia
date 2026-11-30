-- Prove2me | Theorems.hex_1a.hex_cc.Thm_Auto_aux_reductionBracketLambda_within
-- name    : Auto.aux_reductionBracketLambda_within
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:03.248117+00:00
-- url     : https://prove2.me/theorems/1acc5167-25ce-58e9-8ae3-c94ff86c223d
-- title:
--   Auto: aux reduction Bracket Lambda within
-- statement:
--   The enlarged base scale lies within the expected height budget.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2902-L2908
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L2902-L2908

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

theorem Auto.aux_reductionBracketLambda_within (D : ReductionData) (h : ℕ) :
    WithinSequenceDistance D.a (aux_reductionBracketLambda D h) h := by sorry
