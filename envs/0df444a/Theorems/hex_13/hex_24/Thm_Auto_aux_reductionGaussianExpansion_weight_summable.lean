-- Prove2me | Theorems.hex_13.hex_24.Thm_Auto_aux_reductionGaussianExpansion_weight_summable
-- name    : Auto.aux_reductionGaussianExpansion_weight_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:56.465784+00:00
-- url     : https://prove2.me/theorems/1324907b-a302-540d-93a3-add2e5b627ee
-- title:
--   Auto: aux reduction Gaussian Expansion weight summable
-- statement:
--   The reduction Gaussian-expansion weights form a summable two-parameter
--   geometric family.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5395-L5414
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5395-L5414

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

theorem Auto.aux_reductionGaussianExpansion_weight_summable :
    Summable gaussianExpansionWeight := by sorry
