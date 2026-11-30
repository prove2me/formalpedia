-- Prove2me | Theorems.hex_40.hex_fd.Thm_DirichletTransform_carlsonRPolynomialNumerator_one
-- name    : DirichletTransform.carlsonRPolynomialNumerator_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:02:54.846546+00:00
-- url     : https://prove2.me/theorems/40fd1691-7219-5b77-bf94-a7e91da62050
-- title:
--   Dirichlet Transform: carlson RPolynomial Numerator one
-- statement:
--   The Pochhammer numerator in degree one is the weighted linear form
--   `∑ i, b i * z i`, as in Carlson's formula 5.7(2).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L88-L137
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L88-L137

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRPolynomialNumerator_one (b z : ι → ℂ) :
    carlsonRPolynomialNumerator 1 b z = ∑ i, b i * z i := by sorry
