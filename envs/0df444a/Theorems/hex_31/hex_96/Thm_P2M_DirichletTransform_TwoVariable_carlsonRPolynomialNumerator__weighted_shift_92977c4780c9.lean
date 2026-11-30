-- Prove2me | Theorems.hex_31.hex_96.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__weighted_shift_92977c4780c9
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__weighted_shift_92977c4780c9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:37:38.722049+00:00
-- url     : https://prove2.me/theorems/3196d810-5ade-4d6b-8d30-245a3c2e2e59
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  weighted shift 92977c4780c9: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  weighted shift 92977c4780c9
-- statement:
--   The weighted sum of the two parameter shifts only depends on the total parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L41-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L41-L54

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

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__weighted_shift_92977c4780c9 (n : ℕ) (p q x y : ℂ) :
    p * carlsonRPolynomialNumerator₂ n (p + 1) q x y +
      q * carlsonRPolynomialNumerator₂ n p (q + 1) x y =
        (p + q + n) * carlsonRPolynomialNumerator₂ n p q x y := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_weighted_shift» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__weighted_shift_92977c4780c9
