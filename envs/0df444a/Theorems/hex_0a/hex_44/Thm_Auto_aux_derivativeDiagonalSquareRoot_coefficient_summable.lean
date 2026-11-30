-- Prove2me | Theorems.hex_0a.hex_44.Thm_Auto_aux_derivativeDiagonalSquareRoot_coefficient_summable
-- name    : Auto.aux_derivativeDiagonalSquareRoot_coefficient_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:02:27.46732+00:00
-- url     : https://prove2.me/theorems/0a441a09-b731-57b4-a436-a5325513543b
-- title:
--   Auto: aux derivative Diagonal Square Root coefficient summable
-- statement:
--   For source label
--    `Auto.derivativeDiagonalSquareRoot_differentiable` and
--    public theorem
--   `derivativeDiagonalSquareRoot_bound`, this makes the positive Gaussian-mixture coefficients
--   summable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8917-L8920
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L8917-L8920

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

theorem Auto.aux_derivativeDiagonalSquareRoot_coefficient_summable :
    Summable aux_sqrtGaussianCoefficient := by sorry
