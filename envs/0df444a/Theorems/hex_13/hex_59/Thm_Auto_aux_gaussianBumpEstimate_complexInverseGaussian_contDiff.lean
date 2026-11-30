-- Prove2me | Theorems.hex_13.hex_59.Thm_Auto_aux_gaussianBumpEstimate_complexInverseGaussian_contDiff
-- name    : Auto.aux_gaussianBumpEstimate_complexInverseGaussian_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:53.131237+00:00
-- url     : https://prove2.me/theorems/13598f39-b7dc-481c-85df-d1d182e01584
-- title:
--   Auto: aux gaussian Bump Estimate complex Inverse Gaussian cont Diff
-- statement:
--   For `Auto.gaussianBumpEstimate`, the complex-valued
--    reciprocal Gaussian is smooth.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10657-L10660
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L10657-L10660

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

theorem Auto.aux_gaussianBumpEstimate_complexInverseGaussian_contDiff (n : ℕ) :
    ContDiff ℝ (n + 1) (fun x : ℝ => (((Auto.gaussian x)⁻¹ : ℝ) : ℂ)) := by sorry
