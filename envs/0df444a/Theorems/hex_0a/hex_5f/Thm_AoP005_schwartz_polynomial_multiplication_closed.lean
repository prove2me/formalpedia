-- Prove2me | Theorems.hex_0a.hex_5f.Thm_AoP005_schwartz_polynomial_multiplication_closed
-- name    : AoP005.schwartz_polynomial_multiplication_closed
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T17:22:00.962769+00:00
-- url     : https://prove2.me/theorems/0a5f8dcb-e3f4-5d87-9236-c1048f3f2c59
-- title:
--   Building block — polynomial multiplication preserves Schwartz
-- statement:
--   Multiplication by any real polynomial maps Schwartz functions to Schwartz functions (polynomials are slowly growing smooth functions; Mathlib's SchwartzMap stability under slowly growing multiplication). The position-operator building block of AoP #005 question 3.
-- source:
--   https://assumptionsofphysics.org/problems/005-BetterQuantumStateSpace

import Mathlib

namespace AoP005
theorem schwartz_polynomial_multiplication_closed (n : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, ∀ x, g x = (p.eval x : ℂ) * f x := by sorry
end AoP005
