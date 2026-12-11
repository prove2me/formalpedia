-- Prove2me | solution 1 for YM190.zero_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:48:13.001563+00:00
-- url     : https://prove2.me/submissions/77f580eb-5ce1-43dd-8563-5130827f63ec

theorem solution (a : Nat) : 0 * a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih
