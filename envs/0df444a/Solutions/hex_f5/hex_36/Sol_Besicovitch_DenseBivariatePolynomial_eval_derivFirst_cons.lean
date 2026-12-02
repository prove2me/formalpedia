-- Prove2me | solution 1 for Besicovitch.DenseBivariatePolynomial.eval_derivFirst_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:03.270956+00:00
-- url     : https://prove2.me/submissions/a5ae2677-12be-4786-9059-daadee4db79f

module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Rat.Cast.Order
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add
public import Theorems.hex_bd.hex_df.Thm_Besicovitch_DenseBivariatePolynomial_eval_add

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.DenseBivariatePolynomial
namespace Besicovitch.DenseBivariatePolynomial
theorem _root_.solution (a : DenseUnivariate) (p : DenseBivariatePolynomial)
    (x y : ℝ) :
    eval (derivFirst (a :: p)) x y = eval p x y + x * eval (derivFirst p) x y := by
  simp [derivFirst, eval_add, eval, DenseUnivariate.eval]
end Besicovitch.DenseBivariatePolynomial
