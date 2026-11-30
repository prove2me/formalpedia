-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.answer_rule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:49:38.424261+00:00
-- url     : https://prove2.me/submissions/aa40175c-5f0d-4e32-8784-b2ac51f64166

import Mathlib

set_option autoImplicit false

theorem solution (J : ℕ) (z : Fin J → ℤ) (count : ℤ) (hcount : 0 ≤ count)
    (hz : ∀ j, count ≤ z j) (hex : ∃ j, z j = count) :
    (∀ j, 0 < z j) ↔ 0 < count := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hex
    rw [← hj]; exact h j
  · intro h j
    exact lt_of_lt_of_le h (hz j)
