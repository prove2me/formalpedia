-- Prove2me | solution 1 for YM183.nat_le_of_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:41:49.778001+00:00
-- url     : https://prove2.me/submissions/04077a35-5fe7-4874-a240-3d56af3a6371

theorem solution (a b c : Nat) (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.le_of_succ_le_succ h)
