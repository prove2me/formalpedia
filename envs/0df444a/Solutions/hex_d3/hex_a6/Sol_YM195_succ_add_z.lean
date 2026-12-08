-- Prove2me | solution 1 for YM195.succ_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:18:17.490625+00:00
-- url     : https://prove2.me/submissions/70643430-9de7-4ab4-8258-4a2774844f23

theorem solution (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
