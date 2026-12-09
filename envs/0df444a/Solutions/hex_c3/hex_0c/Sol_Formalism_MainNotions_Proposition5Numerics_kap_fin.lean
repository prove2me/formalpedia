-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.kap_fin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:20:13.354533+00:00
-- url     : https://prove2.me/submissions/9e6a9e50-06bd-496d-b1ca-fa188d6c2d13

import Mathlib
set_option autoImplicit false

theorem solution (N k ℓ : ℝ) (hN : 0 ≤ N) (hk : 1 ≤ k) (hℓ : 0 ≤ ℓ) : N * (k * (2 * ℓ)) ≤ 20 * (N * k ^ 2 * ℓ) := by
  have h1 : 0 ≤ N * ℓ := mul_nonneg hN hℓ
  have h2 : k ≤ k ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]
