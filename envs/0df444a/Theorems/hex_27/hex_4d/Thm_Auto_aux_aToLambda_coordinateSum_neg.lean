-- Prove2me | Theorems.hex_27.hex_4d.Thm_Auto_aux_aToLambda_coordinateSum_neg
-- name    : Auto.aux_aToLambda.coordinateSum_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:37:26.772702+00:00
-- url     : https://prove2.me/theorems/274df7fa-d661-5c0f-b228-465e3a0153bb
-- title:
--   aux a To Lambda: coordinate Sum neg
-- statement:
--   The aux a To Lambda construction uses the coordinate Sum neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L373-L375
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L373-L375

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}

theorem Auto.aux_aToLambda.coordinateSum_neg (d : ℕ) (x : RealVector d) :
    coordinateSum (-x) = -coordinateSum x := by sorry
