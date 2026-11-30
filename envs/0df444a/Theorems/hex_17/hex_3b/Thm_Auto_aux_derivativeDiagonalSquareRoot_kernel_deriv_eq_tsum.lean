-- Prove2me | Theorems.hex_17.hex_3b.Thm_Auto_aux_derivativeDiagonalSquareRoot_kernel_deriv_eq_tsum
-- name    : Auto.aux_derivativeDiagonalSquareRoot_kernel_deriv_eq_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:33.456467+00:00
-- url     : https://prove2.me/theorems/173ba662-f76c-59fb-ac67-d8a97cd1460c
-- title:
--   Auto: aux derivative Diagonal Square Root kernel deriv eq tsum
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this identifies the derivative of the square-root
--   Gaussian kernel with its differentiated mixture.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9168-L9172
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9168-L9172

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

theorem Auto.aux_derivativeDiagonalSquareRoot_kernel_deriv_eq_tsum (x : ℝ) :
    deriv aux_sqrtGaussianDecayKernel x =
      ∑' n : ℕ, aux_sqrtGaussianCoefficient n *
        deriv (gaussianRescale (Real.sqrt ((n + 1 : ℕ) : ℝ))) x := by sorry
