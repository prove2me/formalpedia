-- Prove2me | solution 1 for YM195.zero_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:23:53.471996+00:00
-- url     : https://prove2.me/submissions/f8dbce40-573d-4003-ace9-36dc213022f4

theorem solution (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih
