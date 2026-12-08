-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.discountFactorNonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:04:21.265416+00:00
-- url     : https://prove2.me/submissions/4ccb7004-abc1-43c3-b7c1-9c62dc37a961

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution (t : Real) : 0 ≤ Real.exp (-t) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
