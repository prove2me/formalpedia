-- Prove2me | Theorems.hex_2b.hex_48.Thm_P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__firstQuadratic_even_624cefb225d6
-- name    : P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__firstQuadratic_even_624cefb225d6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:17:37.432707+00:00
-- url     : https://prove2.me/theorems/2b48db67-6603-5d9a-bf91-c0ae8a0a22a6
-- title:
--   P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  first Quadratic even 624cefb225d6: P2 M Dirichlet Transform Two Variable carlson RPolynomial Numerator  first Quadratic even 624cef
-- statement:
--   Division-free polynomial form of the even-degree first quadratic transformation 6.9-8.
--   It is valid at exceptional parameters because no Pochhammer symbol is divided out.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L163-L171
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/Quadratic/Polynomial.lean#L163-L171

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

theorem P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__firstQuadratic_even_624cefb225d6
    (n : ℕ) (β x y : ℂ) :
    (ascPochhammer ℂ n).eval (β + 1 / 2) *
        carlsonRPolynomialNumerator₂ (2 * n) β β x y =
      (ascPochhammer ℂ (2 * n)).eval (2 * β) *
        carlsonRPolynomialNumerator₂ n (β + n) (1 / 2 - n)
          (arithmeticMeanSq x y) (geometricMeanSq x y) := by sorry

alias «DirichletTransform».«TwoVariable».«carlsonRPolynomialNumerator₂_firstQuadratic_even» := P2M_DirichletTransform_TwoVariable_carlsonRPolynomialNumerator__firstQuadratic_even_624cefb225d6
