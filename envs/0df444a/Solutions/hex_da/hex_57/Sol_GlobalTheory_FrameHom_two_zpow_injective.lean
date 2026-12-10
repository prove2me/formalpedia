-- Prove2me | solution 1 for GlobalTheory.FrameHom.two_zpow_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T12:56:18.164483+00:00
-- url     : https://prove2.me/submissions/a41d6cbb-b05c-4622-9ecf-02d773632ec6

import Mathlib
theorem solution {K : Type} [Field K] [CharZero K] {m n : ℤ} (h : (2 : K) ^ m = 2 ^ n) : m = n := by
  have : (2:ℚ) ^ m = 2 ^ n := by
    apply Rat.cast_injective (α := K)
    push_cast
    exact h
  exact zpow_right_injective₀ (by norm_num) (by norm_num) this
