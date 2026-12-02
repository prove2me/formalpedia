-- Prove2me | Theorems.hex_02.hex_b7.Thm_Besicovitch_DenseUnivariate_eval_deriv_cons
-- name    : Besicovitch.DenseUnivariate.eval_deriv_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:38.741756+00:00
-- url     : https://prove2.me/theorems/02b7995b-fd7a-5e2e-8fef-0de2b53d2afa
-- title:
--   Dense Univariate: eval deriv cons
-- statement:
--   The Dense Univariate construction uses the eval deriv cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L99-L101
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L99-L101

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate

theorem Besicovitch.DenseUnivariate.eval_deriv_cons (a : ℚ) (p : DenseUnivariate) (x : ℝ) :
    eval (deriv (a :: p)) x = eval p x + x * eval (deriv p) x := by sorry
