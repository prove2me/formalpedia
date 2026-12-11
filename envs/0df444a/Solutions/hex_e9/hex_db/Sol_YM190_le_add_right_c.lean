-- Prove2me | solution 1 for YM190.le_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:50:31.83929+00:00
-- url     : https://prove2.me/submissions/098e28fb-21f9-416a-99c9-11a1ae73b99f

theorem solution (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ k ih => exact Nat.le.step ih
