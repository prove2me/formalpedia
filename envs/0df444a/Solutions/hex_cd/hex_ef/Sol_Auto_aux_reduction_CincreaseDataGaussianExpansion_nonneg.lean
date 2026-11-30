-- Prove2me | solution 1 for Auto.aux_reduction_CincreaseDataGaussianExpansion_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:27:17.505265+00:00
-- url     : https://prove2.me/submissions/2edcce2f-56c9-4a09-ac15-f87587c70a42

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_b5.hex_f9.Thm_Auto_aux_reduction_Crho_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution :
    0 ≤ C_increaseDataGaussianExpansion := by
  unfold C_increaseDataGaussianExpansion C_increaseDataBracketDomination
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (by positivity) aux_reduction_Crho_nonneg)
end Auto
