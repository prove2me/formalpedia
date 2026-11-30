-- Prove2me | Theorems.hex_36.hex_18.Thm_Auto_aux_aToLambda_coordinateToEuclidean_measurePreserving
-- name    : Auto.aux_aToLambda.coordinateToEuclidean_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:06:36.36974+00:00
-- url     : https://prove2.me/theorems/3618cba8-3e0c-5423-8093-d64509fdefb5
-- title:
--   aux a To Lambda: coordinate To Euclidean measure Preserving
-- statement:
--   The aux a To Lambda construction uses the coordinate To Euclidean measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L165-L170
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L165-L170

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

theorem Auto.aux_aToLambda.coordinateToEuclidean_measurePreserving (d : ℕ) (i : Fin (d + 1)) :
    MeasurePreserving (coordinateToEuclidean d i) volume volume := by sorry
