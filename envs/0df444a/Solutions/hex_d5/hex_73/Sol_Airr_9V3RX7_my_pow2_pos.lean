-- Prove2me | solution 1 for Airr_9V3RX7.my_pow2_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:20:05.837774+00:00
-- url     : https://prove2.me/submissions/f0003830-e2b2-4d7d-8b61-f3eed75c56c5

theorem solution : ∀ n : Nat, 0 < 2 ^ n := by
  intro n
  exact Nat.two_pow_pos n
