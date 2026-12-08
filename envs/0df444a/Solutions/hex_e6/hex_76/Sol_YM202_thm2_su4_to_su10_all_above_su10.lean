-- Prove2me | solution 1 for YM202.thm2_su4_to_su10_all_above_su10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:42.848921+00:00
-- url     : https://prove2.me/submissions/d7846fae-6193-4897-be70-d47d47c2398f


theorem solution :
    10175 < 10275 ∧ 10275 < 10520 ∧ 10520 < 10685 ∧
    10685 < 11003 ∧ 11003 < 11174 ∧ 11174 < 11604 ∧ 9949 < 9984 := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
