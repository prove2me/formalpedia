-- Prove2me | Theorems.hex_1d.hex_ca.Thm_Auto_aux_fourScaleFrequency_mul_sqrt_eq_phiDifference
-- name    : Auto.aux_fourScaleFrequency_mul_sqrt_eq_phiDifference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:00:01.430165+00:00
-- url     : https://prove2.me/theorems/1dca8bd3-c109-5ffc-b0d8-5c97c182b74b
-- title:
--   Auto: aux four Scale Frequency mul sqrt eq phi Difference
-- statement:
--   The interior four-scale frequency is cancelled by one square-root Gaussian factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4047-L4070
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4047-L4070

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_fourScaleFrequency_mul_sqrt_eq_phiDifference
    (phiHat : ℝ → ℂ) (muMinus muPlus lambdaMinus lambdaPlus u : ℝ)
    (hmuMinus : 0 < muMinus) (hmuScale : 2 * muMinus ≤ muPlus) :
    fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus
        (-(1 / 2 : ℝ)) u *
      (Real.sqrt (Auto.gaussian (muMinus * u) -
        Auto.gaussian (muPlus * u)) : ℂ) =
      phiHat (lambdaMinus * u) - phiHat (lambdaPlus * u) := by sorry
