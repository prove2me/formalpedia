-- Prove2me | Theorems.hex_10.hex_d8.Thm_Besicovitch_DenseUnivariate_abs_eval_le_coefficientL1Norm
-- name    : Besicovitch.DenseUnivariate.abs_eval_le_coefficientL1Norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:38.694402+00:00
-- url     : https://prove2.me/theorems/10d8ca85-c863-5cb1-8b3b-fd5794911b76
-- title:
--   Dense Univariate: abs eval le coefficient L1 Norm
-- statement:
--   The coefficient norm bounds evaluation on the unit interval.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L119-L131
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L119-L131

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate

theorem Besicovitch.DenseUnivariate.abs_eval_le_coefficientL1Norm (p : DenseUnivariate) {x : ℝ} (hx : |x| ≤ 1) :
    |eval p x| ≤ (coefficientL1Norm p : ℝ) := by sorry
