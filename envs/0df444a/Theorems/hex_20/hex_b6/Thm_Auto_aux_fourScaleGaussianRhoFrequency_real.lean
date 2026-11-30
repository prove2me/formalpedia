-- Prove2me | Theorems.hex_20.hex_b6.Thm_Auto_aux_fourScaleGaussianRhoFrequency_real
-- name    : Auto.aux_fourScaleGaussianRhoFrequency_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:05:02.797919+00:00
-- url     : https://prove2.me/theorems/20b670aa-ef96-5215-affa-1b68a4248b0d
-- title:
--   Auto: aux four Scale Gaussian Rho Frequency real
-- statement:
--   The Auto construction uses the aux four Scale Gaussian Rho Frequency real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3727-L3740
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3727-L3740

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

theorem Auto.aux_fourScaleGaussianRhoFrequency_real
    (muMinus muPlus lambdaMinus lambdaPlus nu xi : ℝ) :
    ∃ r : ℝ,
      fourScaleGaussianRhoFrequency
          (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
          muMinus muPlus lambdaMinus lambdaPlus nu xi = r := by sorry
