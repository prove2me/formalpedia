-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.expNonnegRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:46.225554+00:00
-- url     : https://prove2.me/submissions/9bb9f655-c08a-4127-b56b-62c588e36057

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
