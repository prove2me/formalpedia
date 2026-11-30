-- Prove2me | Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
-- name    : DirichletTransform.carlsonPowerPolynomial_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:37.14434+00:00
-- url     : https://prove2.me/theorems/2cf38f2b-bc37-5c0a-904c-088ee12c0f79
-- title:
--   Dirichlet Transform: carlson Power Polynomial zero
-- statement:
--   Carlson's degree-zero power polynomial is the constant polynomial one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L165-L167
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/Coefficients.lean#L165-L167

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

theorem DirichletTransform.carlsonPowerPolynomial_zero (z : ι → ℂ) :
    carlsonPowerPolynomial 0 z = 1 := by sorry
