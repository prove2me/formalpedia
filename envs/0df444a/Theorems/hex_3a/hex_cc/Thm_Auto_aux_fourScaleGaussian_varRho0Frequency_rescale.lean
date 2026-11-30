-- Prove2me | Theorems.hex_3a.hex_cc.Thm_Auto_aux_fourScaleGaussian_varRho0Frequency_rescale
-- name    : Auto.aux_fourScaleGaussian_varRho0Frequency_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:03.176005+00:00
-- url     : https://prove2.me/theorems/3accf44b-a634-44ec-87c5-8606f1f8121d
-- title:
--   Auto: aux four Scale Gaussian var Rho0 Frequency rescale
-- statement:
--   The first multiplier is a rescaled Gaussian-bump quotient.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15075-L15087
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15075-L15087

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_fourScaleGaussian_varRho0Frequency_rescale (phiHat : ℝ → ℂ)
    (muMinus lambdaMinus nu : ℝ) (hlambdaMinus : lambdaMinus ≠ 0) :
    (fun xi : ℝ => gaussianBumpQuotient
      (muMinus * Real.sqrt |nu| / lambdaMinus) phiHat (lambdaMinus * xi)) =
      fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu := by sorry
