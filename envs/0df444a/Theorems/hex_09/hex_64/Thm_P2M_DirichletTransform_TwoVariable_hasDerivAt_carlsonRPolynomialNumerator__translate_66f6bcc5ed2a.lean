-- Prove2me | Theorems.hex_09.hex_64.Thm_P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__translate_66f6bcc5ed2a
-- name    : P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__translate_66f6bcc5ed2a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:29.613128+00:00
-- url     : https://prove2.me/theorems/0964f1af-6b52-412d-9a73-a66caa4558ab
-- title:
--   P2 M Dirichlet Transform Two Variable has Deriv At carlson RPolynomial Numerator  translate 66f6bcc5ed2a: P2 M Dirichlet Transform Two Variable has Deriv At carlson RPolynomial Numerator  translate 66
-- statement:
--   Simultaneously translating the nodes lowers the degree without shifting the parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L81-L106
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/PolynomialDifferential.lean#L81-L106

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

theorem P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__translate_66f6bcc5ed2a (n : ℕ) (p q x y w : ℂ) :
    HasDerivAt (fun t => carlsonRPolynomialNumerator₂ (n + 1) p q (x + t) (y + t))
      ((n + 1 : ℂ) * (p + q + n) *
        carlsonRPolynomialNumerator₂ n p q (x + w) (y + w)) w := by sorry

alias «DirichletTransform».«TwoVariable».«hasDerivAt_carlsonRPolynomialNumerator₂_translate» := P2M_DirichletTransform_TwoVariable_hasDerivAt_carlsonRPolynomialNumerator__translate_66f6bcc5ed2a
