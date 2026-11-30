-- Prove2me | Theorems.hex_16.hex_ea.Thm_Auto_aux_gaussianBumpDecomposition_inverseGaussianScaled_continuous
-- name    : Auto.aux_gaussianBumpDecomposition_inverseGaussianScaled_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:24:33.385614+00:00
-- url     : https://prove2.me/theorems/16ea4081-4c6c-5220-a8f1-ba7e00e59da8
-- title:
--   Auto: aux gaussian Bump Decomposition inverse Gaussian Scaled continuous
-- statement:
--   Auxiliary for gaussianBumpDecomposition: reciprocals of scaled Gaussians are continuous.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14398-L14404
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14398-L14404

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

theorem Auto.aux_gaussianBumpDecomposition_inverseGaussianScaled_continuous (a : ℝ) :
    Continuous (fun x : ℝ => (Auto.gaussian (a * x) : ℂ)⁻¹) := by sorry
