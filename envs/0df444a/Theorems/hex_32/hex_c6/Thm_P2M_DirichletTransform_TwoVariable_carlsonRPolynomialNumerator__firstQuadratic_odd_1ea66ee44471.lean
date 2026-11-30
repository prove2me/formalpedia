-- Prove2me | Theorems.hex_32.hex_c6.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__firstQuadratic_odd_1ea66ee44471
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__firstQuadratic_odd_1ea66ee44471
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:27.141286+00:00
-- url     : https://prove2.me/theorems/32c6a977-03fe-5989-942b-f820ec53f6c3
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  first Quadratic odd 1ea66ee44471: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  first Quadratic odd 1ea66ee4
-- statement:
--   Division-free polynomial form of the odd-degree first quadratic transformation 6.9-9.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L174-L184
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L174-L184

module
public import Definitions.hex_d0.hex_0e.Def_Carlson_TwoVariable_Quadratic_Geometry
public import Definitions.hex_54.hex_f5.Def_Carlson_TwoVariable_PolynomialDifferential
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_4b.hex_b4.Def_Carlson_TwoVariable_Quadratic_Polynomial
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__firstQuadratic_odd_1ea66ee44471
    (n : ℕ) (β x y : ℂ) :
    (ascPochhammer ℂ n).eval (β + 1 / 2) *
        carlsonRPolynomialNumerator₂ (2 * n + 1) β β x y =
      ((x + y) / 2) * (ascPochhammer ℂ (2 * n + 1)).eval (2 * β) *
        carlsonRPolynomialNumerator₂ n (1 + β + n) (-1 / 2 - n)
          (arithmeticMeanSq x y) (geometricMeanSq x y) := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_firstQuadratic_odd» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__firstQuadratic_odd_1ea66ee44471
