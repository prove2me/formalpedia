-- Prove2me | Theorems.hex_26.hex_18.Thm_AlMaktryGunay2026_intro_example
-- name    : AlMaktryGunay2026.intro_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:05:11.700879+00:00
-- url     : https://prove2.me/theorems/2618ee61-b341-57ff-a8c8-968a0117b4b6
-- title:
--   Introduction: ordered evaluation is not multiplicative
-- statement:
--   With x, y substituted by E11 and E12 (in this order) in 2 x 2 matrices over a nontrivial commutative ring, (x - y)(x + y) = x^2 - y^2 as polynomials, x^2 - y^2 evaluates to E11, but the product of the evaluations of x - y and x + y is E11 + E12, which differs from E11.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Section 1, Introduction

import Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
import Mathlib

namespace AlMaktryGunay2026

open Polynomial

theorem intro_example (R : Type*) [CommRing R] [Nontrivial R] :
    let E₁₁ : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 0 1
    let E₁₂ : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
    let x : MvPolynomial (Fin 2) R := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) R := MvPolynomial.X 1
    (x - y) * (x + y) = x ^ 2 - y ^ 2 ∧
    ordEval (x ^ 2 - y ^ 2) ![E₁₁, E₁₂] = E₁₁ ∧
    ordEval (x - y) ![E₁₁, E₁₂] * ordEval (x + y) ![E₁₁, E₁₂] = E₁₁ + E₁₂ ∧
    E₁₁ ≠ E₁₁ + E₁₂ := by
  sorry

end AlMaktryGunay2026
