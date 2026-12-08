-- Prove2me | solution 1 for YM195.zero_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:17:15.111508+00:00
-- url     : https://prove2.me/submissions/39452274-559c-42a1-9904-f0118584da81

theorem solution (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
