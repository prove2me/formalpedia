-- Prove2me | Theorems.hex_28.hex_59.Thm_Auto_aux_gaussianBumpDecomposition_varRho1Frequency_compactSupport
-- name    : Auto.aux_gaussianBumpDecomposition_varRho1Frequency_compactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:55:34.898111+00:00
-- url     : https://prove2.me/theorems/2859267d-490e-432c-a771-d27188332a56
-- title:
--   Auto: aux gaussian Bump Decomposition var Rho1 Frequency compact Support
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the second frequency component has compact support.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14540-L14548
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14540-L14548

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

theorem Auto.aux_gaussianBumpDecomposition_varRho1Frequency_compactSupport (phiHat : ℝ → ℂ)
    {lambdaPlus : ℝ} (hlambdaPlus : 0 < lambdaPlus)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) (muMinus nu : ℝ) :
    HasCompactSupport (fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu) := by sorry
