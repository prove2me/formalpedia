-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.expNonnegRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.086423+00:00
-- url     : https://prove2.me/submissions/d9391f93-cf73-43d0-9489-23c7bfd285dc

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution
    (x : Real) : 0 ≤ Real.exp x := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
