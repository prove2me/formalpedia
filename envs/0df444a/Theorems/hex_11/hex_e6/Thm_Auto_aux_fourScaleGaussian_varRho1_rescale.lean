-- Prove2me | Theorems.hex_11.hex_e6.Thm_Auto_aux_fourScaleGaussian_varRho1_rescale
-- name    : Auto.aux_fourScaleGaussian_varRho1_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:52:08.166667+00:00
-- url     : https://prove2.me/theorems/11e6b0b5-b1db-59dc-9786-6d6764fe8223
-- title:
--   Auto: aux four Scale Gaussian var Rho1 rescale
-- statement:
--   The Auto construction uses the aux four Scale Gaussian var Rho1 rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15112-L15119
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15112-L15119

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

theorem Auto.aux_fourScaleGaussian_varRho1_rescale (phiHat : ℝ → ℂ)
    (muMinus lambdaPlus nu : ℝ) (hlambdaPlus : lambdaPlus ≠ 0) :
    fourScaleGaussianVarRho1 phiHat muMinus lambdaPlus nu =
      fun x : ℝ => -FourierTransformInv.fourierInv (fun xi : ℝ => gaussianBumpQuotient
        (muMinus * Real.sqrt |nu| / lambdaPlus) phiHat (lambdaPlus * xi)) x := by sorry
