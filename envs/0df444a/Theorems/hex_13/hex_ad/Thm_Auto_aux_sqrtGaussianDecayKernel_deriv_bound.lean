-- Prove2me | Theorems.hex_13.hex_ad.Thm_Auto_aux_sqrtGaussianDecayKernel_deriv_bound
-- name    : Auto.aux_sqrtGaussianDecayKernel_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:52:40.130743+00:00
-- url     : https://prove2.me/theorems/13ada01d-f128-57ac-bf21-e1500f495cd7
-- title:
--   Auto: aux sqrt Gaussian Decay Kernel deriv bound
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this is the quadratic derivative bound for the
--   square-root Gaussian kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9181-L9223
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L9181-L9223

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

theorem Auto.aux_sqrtGaussianDecayKernel_deriv_bound (x : ℝ) :
    |deriv aux_sqrtGaussianDecayKernel x| ≤
      C_gaussianBumpDecay 1 2 * bracketBump x ^ 2 := by sorry
