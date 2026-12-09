-- Prove2me | solution 1 for Airr_9H3VM3.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:57:13.431814+00:00
-- url     : https://prove2.me/submissions/2dda95b5-97e6-4f0b-9a4f-3b701b278ce7

theorem solution (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ k ih => exact Nat.le.step ih
