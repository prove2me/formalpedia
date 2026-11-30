-- Prove2me | Theorems.hex_45.hex_bf.Thm_DirichletTransform_regCarlsonR_const
-- name    : DirichletTransform.regCarlsonR_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:02:35.111226+00:00
-- url     : https://prove2.me/theorems/45bf7453-a8bb-4d19-aad2-07140fc79b08
-- title:
--   Dirichlet Transform: reg Carlson R const
-- statement:
--   The restriction of a regularized R-polynomial to the diagonal, corresponding to
--   Carlson's equation 5.7(3).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L94-L98
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Basic.lean#L94-L98

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonR_const (n : ℕ) (w : ℂ) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) :
    regCarlsonR n (fun _ => w) b = w ^ n / Gamma (∑ i, b i) := by sorry
