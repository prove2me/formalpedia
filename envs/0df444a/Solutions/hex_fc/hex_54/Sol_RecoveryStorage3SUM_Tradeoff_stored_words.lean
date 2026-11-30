-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.stored_words
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:57.253826+00:00
-- url     : https://prove2.me/submissions/6f4c1d27-e511-43a3-a764-ec24eeb30d58

import Mathlib
set_option autoImplicit false
theorem solution (n a b r J K : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hr : r ≤ n) (hn : 1 ≤ n) :
    a + b + r + J * (1 + K * a) ≤ (3 + J + J * K) * n := by
  have h1 : J * (1 + K * a) ≤ J * n + J * K * n := by
    have : K * a ≤ K * n := Nat.mul_le_mul_left K ha
    calc J * (1 + K * a) ≤ J * (n + K * n) := Nat.mul_le_mul_left J (by omega)
      _ = J * n + J * K * n := by ring
  nlinarith [Nat.zero_le (J * K * n)]
