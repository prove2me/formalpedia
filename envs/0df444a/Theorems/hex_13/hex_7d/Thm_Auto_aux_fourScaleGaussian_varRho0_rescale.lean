-- Prove2me | Theorems.hex_13.hex_7d.Thm_Auto_aux_fourScaleGaussian_varRho0_rescale
-- name    : Auto.aux_fourScaleGaussian_varRho0_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:51:42.822801+00:00
-- url     : https://prove2.me/theorems/137dda30-5ddf-52b0-aac5-208139b26c5d
-- title:
--   Auto: aux four Scale Gaussian var Rho0 rescale
-- statement:
--   The Auto construction uses the aux four Scale Gaussian var Rho0 rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15104-L15110
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15104-L15110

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

theorem Auto.aux_fourScaleGaussian_varRho0_rescale (phiHat : ℝ → ℂ)
    (muMinus lambdaMinus nu : ℝ) (hlambdaMinus : lambdaMinus ≠ 0) :
    fourScaleGaussianVarRho0 phiHat muMinus lambdaMinus nu =
      FourierTransformInv.fourierInv (fun xi : ℝ => gaussianBumpQuotient
        (muMinus * Real.sqrt |nu| / lambdaMinus) phiHat (lambdaMinus * xi)) := by sorry
