-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_phiDifference_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:38:01.46328+00:00
-- url     : https://prove2.me/submissions/0838caa8-978d-430e-95af-e38b342ece43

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
    {lambdaMinus lambdaPlus : ℝ} (hlambdaMinus : 0 < lambdaMinus)
    (hlambdaPlus : 0 < lambdaPlus) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) :
    HasCompactSupport (fun xi : ℝ => phiHat (lambdaMinus * xi) - phiHat (lambdaPlus * xi)) := by
  have hminus := aux_gaussianBumpDecomposition_scaledSupport hlambdaMinus hsupp
  have hplus := aux_gaussianBumpDecomposition_scaledSupport hlambdaPlus hsupp
  change HasCompactSupport
    ((fun xi : ℝ => phiHat (lambdaMinus * xi)) - fun xi : ℝ => phiHat (lambdaPlus * xi))
  exact hminus.sub hplus
end Auto
