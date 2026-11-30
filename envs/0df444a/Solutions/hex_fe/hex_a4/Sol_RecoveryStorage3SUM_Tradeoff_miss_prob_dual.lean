-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.miss_prob_dual
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:59:34.746331+00:00
-- url     : https://prove2.me/submissions/8941c805-99a1-4605-ae70-f566c7c866ae

import Mathlib

set_option autoImplicit false

theorem solution (a b m : ℕ) (hb : b ≤ a) (hm : m ≤ b) :
    b.choose m * a.choose (a - b) = a.choose m * (a - m).choose (a - b) := by
  have h := Nat.choose_mul (n := a) (k := b) (s := m) hm
  rw [Nat.choose_symm hb, show a - b = (a - m) - (b - m) by omega,
    Nat.choose_symm (show b - m ≤ a - m by omega)]
  rw [mul_comm]; exact h
