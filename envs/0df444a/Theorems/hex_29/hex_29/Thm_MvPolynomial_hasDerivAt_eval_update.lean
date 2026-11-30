-- Prove2me | Theorems.hex_29.hex_29.Thm_MvPolynomial_hasDerivAt_eval_update
-- name    : MvPolynomial.hasDerivAt_eval_update
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:50.044374+00:00
-- url     : https://prove2.me/theorems/29291bc0-9fd8-4d7e-a1cc-20291deb1626
-- title:
--   Mv Polynomial: has Deriv At eval update
-- statement:
--   Formal partial differentiation agrees with differentiating a coordinate slice.
--   No finiteness assumption on the variable type is needed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolynomialDerivatives.lean#L18-L28
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolynomialDerivatives.lean#L18-L28

module
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_21.hex_c6.Def_SeveralComplexVariables_PolynomialDerivatives
set_option autoImplicit true
@[expose] public section
open scoped Classical
public section
noncomputable section
open MvPolynomial
variable {ι : Type*}

theorem MvPolynomial.hasDerivAt_eval_update (p : MvPolynomial ι ℂ) (z : ι → ℂ) (i : ι) (x : ℂ) :
    HasDerivAt (fun w => p.eval (Function.update z i w))
      ((pderiv i p).eval (Function.update z i x)) x := by sorry
