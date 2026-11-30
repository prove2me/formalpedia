-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_varRho0Frequency_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:36:45.77213+00:00
-- url     : https://prove2.me/submissions/0d1e6700-7562-4ed4-9235-7b1afe1417a0

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d6.hex_aa.Thm_Auto_aux_gaussianBumpDecomposition_scaledSupport

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (phiHat : ℝ → ℂ)
    {lambdaMinus : ℝ} (hlambdaMinus : 0 < lambdaMinus)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) (muMinus nu : ℝ) :
    HasCompactSupport (fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu) := by
  have h := aux_gaussianBumpDecomposition_scaledSupport hlambdaMinus hsupp
  change HasCompactSupport ((fun xi : ℝ =>
    (Auto.gaussian (muMinus * Real.sqrt |nu| * xi) : ℂ)⁻¹) *
      fun xi : ℝ => phiHat (lambdaMinus * xi))
  exact h.mul_left
end Auto
