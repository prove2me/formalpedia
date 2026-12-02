-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:05.894155+00:00
-- url     : https://prove2.me/submissions/d7fc9595-0fb7-4cc4-b15c-050d987f98df

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_37.hex_d3.Thm_Besicovitch_DenseUnivariate_eval_neg

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (p : DenseBivariatePolynomial) (x y : ℝ) :
    eval (neg p) x y = -eval p x y := by
  induction p with
  | nil => simp [neg, eval]
  | cons a p hp =>
      simp only [neg] at hp
      simp [neg, eval, DenseUnivariate.eval_neg, hp]
      ring
end Besicovitch.DenseBivariatePolynomial
