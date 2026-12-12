-- Prove2me | solution 1 for IndepPolyCollapseCore.exp_dominates_quad_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:08:51.338438+00:00
-- url     : https://prove2.me/submissions/dcc73826-ba1d-4a01-9b16-4e2c8f5d0f1c

import Mathlib
theorem solution (m : Nat) (hm : 4 ≤ m) :
    6 * ((2 ^ m + m) * (2 ^ m + m)) < 2 ^ (3 * m) := by
  rcases Nat.eq_or_lt_of_le hm with h | h
  · subst h; norm_num
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ^ (3 * m) = 2 ^ m * 2 ^ m * 2 ^ m := by rw [pow_mul']; ring
  have h3 : 32 ≤ 2 ^ m := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h
  have h4 : (2 ^ m + m) * (2 ^ m + m) < 4 * (2 ^ m * 2 ^ m) := by nlinarith
  have h5 : 0 < 2 ^ m * 2 ^ m := by positivity
  rw [h2]; nlinarith
