-- Prove2me | solution 1 for Airr_9H3VM3.one_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:58:46.881989+00:00
-- url     : https://prove2.me/submissions/f3156384-f29e-471e-a416-a3288fec0627

theorem solution (a : Nat) : 1 * a = a := by
  induction a with
  | zero => rfl
  | succ m ihm => exact congrArg (· + 1) ihm
