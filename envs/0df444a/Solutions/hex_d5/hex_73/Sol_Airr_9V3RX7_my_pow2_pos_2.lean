-- Prove2me | solution 2 for Airr_9V3RX7.my_pow2_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:20:19.190183+00:00
-- url     : https://prove2.me/submissions/c6791915-d953-41ab-ab2f-8a33a4823178

theorem solution : ∀ n : Nat, 0 < 2 ^ n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 =>
      have ih := solution n
      Nat.lt_of_lt_of_le ih (Nat.le_mul_of_pos_right (2 ^ n) (Nat.zero_lt_succ 1))
