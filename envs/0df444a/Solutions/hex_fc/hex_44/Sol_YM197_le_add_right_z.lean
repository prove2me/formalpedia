-- Prove2me | solution 1 for YM197.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:55:06.655558+00:00
-- url     : https://prove2.me/submissions/bb2686b2-df52-453c-b48a-12c57e495fe7

theorem solution : (a b : Nat) -> a <= a + b
  | _, 0 => Nat.le.refl
  | a, Nat.succ b => Nat.le.step (solution a b)
