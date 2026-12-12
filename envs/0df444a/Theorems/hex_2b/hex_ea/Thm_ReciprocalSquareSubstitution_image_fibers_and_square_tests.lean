-- Prove2me | Theorems.hex_2b.hex_ea.Thm_ReciprocalSquareSubstitution_image_fibers_and_square_tests
-- name    : ReciprocalSquareSubstitution.image_fibers_and_square_tests
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T19:05:34.203992+00:00
-- url     : https://prove2.me/theorems/2bea8c4a-2d6e-5d7a-968b-adc8263ab9f1
-- title:
--   Image, fibers, and square tests for the reciprocal substitution
-- statement:
--   Let $K$ be a field of characteristic different from two and define $U(h)=h/(h+1)^2$ for $h\ne-1$. Then:
--   1. A parameter $u\in K$ lies in the image of $U$ exactly when $1-4u$ is a square in $K$.
--   2. If $h,k\ne-1$, then $U(h)=U(k)$ exactly when $h=k$ or $hk=1$.
--   3. For any $a\in K$ and $h\ne-1$, the expression $h^2+ah+1$ is a square exactly when $1+(a-2)U(h)$ is a square.
--
--   In particular, the zero parameter has the unique finite lift $h=0$.
-- source:
--   Elementary reciprocal substitution identities in Lean handoff P1, equations (1) and (2), stated over any field of characteristic different from two. Fiber equality is derived by cross multiplication.

import Mathlib

theorem ReciprocalSquareSubstitution.image_fibers_and_square_tests {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0) :
    (∀ u : K, (∃ h : K, h ≠ -1 ∧ u = h / (h + 1) ^ 2) ↔ IsSquare (1 - 4 * u)) ∧
    (∀ h k : K, h ≠ -1 → k ≠ -1 →
      (h / (h + 1) ^ 2 = k / (k + 1) ^ 2 ↔ h = k ∨ h * k = 1)) ∧
    (∀ a h : K, h ≠ -1 →
      (IsSquare (h ^ 2 + a * h + 1) ↔ IsSquare (1 + (a - 2) * (h / (h + 1) ^ 2)))) := by sorry
