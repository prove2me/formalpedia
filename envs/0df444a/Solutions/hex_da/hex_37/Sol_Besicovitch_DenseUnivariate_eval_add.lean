-- Prove2me | solution 1 for Besicovitch.DenseUnivariate.eval_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:54:47.568384+00:00
-- url     : https://prove2.me/submissions/3508c0a9-22a4-402a-a301-5c17085a97f9

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseUnivariate
namespace Besicovitch.DenseUnivariate
theorem _root_.solution (p q : DenseUnivariate) (x : ℝ) :
    eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p hp =>
      cases q with
      | nil => simp [add, eval]
      | cons b q => simp [add, eval, hp]; ring
end Besicovitch.DenseUnivariate
