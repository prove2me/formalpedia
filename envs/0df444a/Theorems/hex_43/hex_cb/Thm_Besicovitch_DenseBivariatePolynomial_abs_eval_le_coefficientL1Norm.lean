-- Prove2me | Theorems.hex_43.hex_cb.Thm_Besicovitch_DenseBivariatePolynomial_abs_eval_le_coefficientL1Norm
-- name    : Besicovitch.DenseBivariatePolynomial.abs_eval_le_coefficientL1Norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:41.908261+00:00
-- url     : https://prove2.me/theorems/43cbf9d0-21f2-51e8-9eaa-bf7c161e8aa6
-- title:
--   Dense Bivariate Polynomial: abs eval le coefficient L1 Norm
-- statement:
--   The coefficient norm bounds evaluation on the real unit square.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L296-L311
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L296-L311

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.abs_eval_le_coefficientL1Norm (p : DenseBivariatePolynomial) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |eval p x y| ≤ (coefficientL1Norm p : ℝ) := by sorry
