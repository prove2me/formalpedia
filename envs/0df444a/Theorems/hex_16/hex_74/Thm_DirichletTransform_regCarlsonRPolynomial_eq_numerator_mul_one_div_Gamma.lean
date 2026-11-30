-- Prove2me | Theorems.hex_16.hex_74.Thm_DirichletTransform_regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma
-- name    : DirichletTransform.regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:49.425306+00:00
-- url     : https://prove2.me/theorems/16741ff2-1dab-4b5c-b951-fc30887575c8
-- title:
--   Dirichlet Transform: reg Carlson RPolynomial eq numerator mul one div Gamma
-- statement:
--   The regularized Carlson polynomial is its Pochhammer numerator times the reciprocal
--   Gamma factor at the translated total parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L141-L162
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L141-L162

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

theorem DirichletTransform.regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma
    (n : ℕ) (b z : ι → ℂ) :
    regCarlsonRPolynomial n b z =
      carlsonRPolynomialNumerator n b z * (Gamma ((∑ i, b i) + n))⁻¹ := by sorry
