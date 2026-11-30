-- Prove2me | Theorems.hex_03.hex_4f.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_step
-- name    : Auto.aux_derivativeDiagonalSquareRoot_coefficient_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:49:16.173813+00:00
-- url     : https://prove2.me/theorems/034f0cf7-d46a-48ed-b3fd-c01e5313f1ae
-- title:
--   Auto: aux derivative Diagonal Square Root coefficient step
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this is the telescoping relation for the positive
--   Gaussian-mixture coefficients.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8863-L8871
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8863-L8871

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

theorem Auto.aux_derivativeDiagonalSquareRoot_coefficient_step (n : ℕ) :
    (2 * (n : ℝ) + 2) * aux_sqrtGaussianCoefficient n -
      (2 * ((n + 1 : ℕ) : ℝ) + 2) * aux_sqrtGaussianCoefficient (n + 1) =
        aux_sqrtGaussianCoefficient n := by sorry
