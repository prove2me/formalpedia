-- Prove2me | Theorems.hex_0f.hex_09.Thm_Auto_aux_derivativeDiagonalSquareRoot_rhoScale_abs_uniform
-- name    : Auto.aux_derivativeDiagonalSquareRoot_rhoScale_abs_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:48.366055+00:00
-- url     : https://prove2.me/theorems/0f09a7ce-f642-4d9d-96d8-ade8b257dc87
-- title:
--   Auto: aux derivative Diagonal Square Root rho Scale abs uniform
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_differentiable`, this gives a uniform bound for the scaled
--   square-root Gaussian kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9332-L9344
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9332-L9344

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

theorem Auto.aux_derivativeDiagonalSquareRoot_rhoScale_abs_uniform {r x : ℝ} (hr : 0 < r) :
    |aux_diagonalSquareRoot_rhoScale r x| ≤ C_squareRootGaussianDecay * r⁻¹ := by sorry
