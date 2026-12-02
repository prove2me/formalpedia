-- Prove2me | Theorems.hex_22.hex_6d.Thm_Besicovitch_DenseBivariatePolynomial_hasDerivAt_eval_second
-- name    : Besicovitch.DenseBivariatePolynomial.hasDerivAt_eval_second
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:59.138426+00:00
-- url     : https://prove2.me/theorems/226d09de-dfe0-5734-960d-2d2091b8d1f2
-- title:
--   Dense Bivariate Polynomial: has Deriv At eval second
-- statement:
--   `derivSecond` computes the derivative along a second-coordinate line.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L281-L293
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L281-L293

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.hasDerivAt_eval_second (p : DenseBivariatePolynomial) (x y : ℝ) :
    letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
    letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
    HasDerivAt (fun v ↦ eval p x v) (eval (derivSecond p) x y) y := by sorry
