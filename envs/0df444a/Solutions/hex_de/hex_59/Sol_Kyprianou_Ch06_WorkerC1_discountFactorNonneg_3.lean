-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.discountFactorNonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.213561+00:00
-- url     : https://prove2.me/submissions/ec019643-b945-44c1-8d9a-c62118ac9b8b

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
