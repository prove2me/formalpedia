-- Prove2me | solution 1 for YM202.succ_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:30:26.95799+00:00
-- url     : https://prove2.me/submissions/f6681fca-e99e-47ae-9025-afbde2257715

theorem solution (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih
