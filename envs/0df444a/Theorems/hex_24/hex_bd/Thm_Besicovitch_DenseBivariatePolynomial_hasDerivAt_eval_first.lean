-- Prove2me | Theorems.hex_24.hex_bd.Thm_Besicovitch_DenseBivariatePolynomial_hasDerivAt_eval_first
-- name    : Besicovitch.DenseBivariatePolynomial.hasDerivAt_eval_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:54:55.725499+00:00
-- url     : https://prove2.me/theorems/24bd8822-322b-5c50-b25d-e08ce453348b
-- title:
--   Dense Bivariate Polynomial: has Deriv At eval first
-- statement:
--   `derivFirst` computes the derivative along a first-coordinate line.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L265-L278
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/DensePolynomial.lean#L265-L278

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial

theorem Besicovitch.DenseBivariatePolynomial.hasDerivAt_eval_first (p : DenseBivariatePolynomial) (x y : ℝ) :
    letI : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
    letI : Module ℝ ℝ := NormedField.toNormedSpace.toModule
    HasDerivAt (fun u ↦ eval p u y) (eval (derivFirst p) x y) x := by sorry
