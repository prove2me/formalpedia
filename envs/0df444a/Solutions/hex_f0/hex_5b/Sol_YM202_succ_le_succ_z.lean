-- Prove2me | solution 1 for YM202.succ_le_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:28:16.948772+00:00
-- url     : https://prove2.me/submissions/171af3f4-3e43-4323-98e5-d69f0ca0e172

theorem solution {a b : Nat} (h : a <= b) : Nat.succ a <= Nat.succ b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih
