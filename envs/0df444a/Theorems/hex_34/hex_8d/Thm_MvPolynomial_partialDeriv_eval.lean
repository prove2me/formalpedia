-- Prove2me | Theorems.hex_34.hex_8d.Thm_MvPolynomial_partialDeriv_eval
-- name    : MvPolynomial.partialDeriv_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:16:46.848995+00:00
-- url     : https://prove2.me/theorems/348d3955-6348-49e5-a2cf-58eacfebe4a2
-- title:
--   Mv Polynomial: partial Deriv eval
-- statement:
--   Coordinate differentiation of a polynomial is evaluation of its formal derivative.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolynomialDerivatives.lean#L31-L33
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolynomialDerivatives.lean#L31-L33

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

theorem MvPolynomial.partialDeriv_eval [Fintype ι] (p : MvPolynomial ι ℂ) (z : ι → ℂ) (i : ι) :
    SeveralComplexVariables.partialDeriv i (fun w => p.eval w) z = (pderiv i p).eval z := by sorry
