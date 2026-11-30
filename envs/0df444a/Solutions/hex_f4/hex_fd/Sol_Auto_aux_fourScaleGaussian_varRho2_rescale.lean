-- Prove2me | solution 1 for Auto.aux_fourScaleGaussian_varRho2_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:40:20.766123+00:00
-- url     : https://prove2.me/submissions/abc2dd00-b3bf-4986-b74c-0cbd480322be

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5d.hex_c4.Thm_Auto_aux_fourScaleGaussian_varRho2Frequency_rescale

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
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ) (hlambdaPlus : lambdaPlus ≠ 0) :
    fourScaleGaussianVarRho2 phiHat muMinus muPlus lambdaMinus lambdaPlus nu =
      FourierTransformInv.fourierInv (fun xi : ℝ => secondGaussianMultiplier phiHat
        (muMinus * Real.sqrt |nu| / lambdaPlus) (lambdaMinus / lambdaPlus)
        (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) / lambdaPlus) nu (lambdaPlus * xi)) := by
  unfold fourScaleGaussianVarRho2
  rw [← aux_fourScaleGaussian_varRho2Frequency_rescale
    phiHat muMinus muPlus lambdaMinus lambdaPlus nu hlambdaPlus]
end Auto
