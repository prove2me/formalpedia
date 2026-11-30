-- Prove2me | Theorems.hex_39.hex_9d.Thm_DirichletTransform_carlsonRPolynomialNumerator_update_of_param_zero
-- name    : DirichletTransform.carlsonRPolynomialNumerator_update_of_param_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:33:32.341306+00:00
-- url     : https://prove2.me/theorems/399dab57-2390-5d04-aac5-9cc2e9e7a5d0
-- title:
--   Dirichlet Transform: carlson RPolynomial Numerator update of param zero
-- statement:
--   A zero parameter makes the polynomial numerator independent of its node.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L31-L46
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/ZeroParameter.lean#L31-L46

module
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRPolynomialNumerator_update_of_param_zero (n : ℕ)
    {b : ι → ℂ} (z : ι → ℂ) (i : ι) (hbi : b i = 0) (w : ℂ) :
    carlsonRPolynomialNumerator n b (Function.update z i w) =
      carlsonRPolynomialNumerator n b z := by sorry
