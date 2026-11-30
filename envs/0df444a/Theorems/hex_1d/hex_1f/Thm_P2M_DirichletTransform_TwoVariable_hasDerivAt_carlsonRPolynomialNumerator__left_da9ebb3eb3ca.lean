-- Prove2me | Theorems.hex_1d.hex_1f.Thm_P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__left_da9ebb3eb3ca
-- name    : P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__left_da9ebb3eb3ca
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:15:54.710446+00:00
-- url     : https://prove2.me/theorems/1d1fb539-5aca-40a9-87be-0518e358441c
-- title:
--   P2 M Dirichlet Transform Two Variable has Deriv At carlson RPolynomial Numerator  left da9ebb3eb3ca: P2 M Dirichlet Transform Two Variable has Deriv At carlson RPolynomial Numerator  left da9ebb3eb3ca
-- statement:
--   Coordinate derivatives of the explicit two-variable numerator.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L57-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L57-L71

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
set_option autoImplicit true
@[expose] public section
open Complex Polynomial Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__left_da9ebb3eb3ca (n : ℕ) (p q x y : ℂ) :
    HasDerivAt (fun w => carlsonRPolynomialNumerator₂ (n + 1) p q w y)
      ((n + 1 : ℂ) * p * carlsonRPolynomialNumerator₂ n (p + 1) q x y) x := by sorry

alias «DirichletTransform».«TwoVariable».«hasDerivAt_carlsonRPolynomialNumerator₂_left» := P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__left_da9ebb3eb3ca
