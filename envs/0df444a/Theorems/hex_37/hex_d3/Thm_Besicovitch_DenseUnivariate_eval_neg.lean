-- Prove2me | Theorems.hex_37.hex_d3.Thm_Besicovitch_DenseUnivariate_eval_neg
-- name    : Besicovitch.DenseUnivariate.eval_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:41.947569+00:00
-- url     : https://prove2.me/theorems/37d322e1-972a-57ab-94a9-cc2e9d645cab
-- title:
--   Dense Univariate: eval neg
-- statement:
--   The Dense Univariate construction uses the eval neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L85-L91
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L85-L91

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate

theorem Besicovitch.DenseUnivariate.eval_neg (p : DenseUnivariate) (x : ℝ) : eval (neg p) x = -eval p x := by sorry
