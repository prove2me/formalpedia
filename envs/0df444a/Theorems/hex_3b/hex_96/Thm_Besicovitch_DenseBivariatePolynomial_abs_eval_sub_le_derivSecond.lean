-- Prove2me | Theorems.hex_3b.hex_96.Thm_Besicovitch_DenseBivariatePolynomial_abs_eval_sub_le_derivSecond
-- name    : Besicovitch.DenseBivariatePolynomial.abs_eval_sub_le_derivSecond
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:55:37.062433+00:00
-- url     : https://prove2.me/theorems/3b96c3e7-8946-5031-99ba-8158db08aa2f
-- title:
--   Dense Bivariate Polynomial: abs eval sub le deriv Second
-- statement:
--   The second formal derivative bounds variation along a vertical line in the unit square.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L328-L339
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L328-L339

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.abs_eval_sub_le_derivSecond (p : DenseBivariatePolynomial) {x y₁ y₂ : ℝ}
    (hx : |x| ≤ 1) (hy₁ : |y₁| ≤ 1) (hy₂ : |y₂| ≤ 1) :
    |eval p x y₂ - eval p x y₁| ≤
      (coefficientL1Norm (derivSecond p) : ℝ) * |y₂ - y₁| := by sorry
