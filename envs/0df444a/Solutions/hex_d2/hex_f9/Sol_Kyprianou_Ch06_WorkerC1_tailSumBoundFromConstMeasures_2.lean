-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.tailSumBoundFromConstMeasures
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:24.566693+00:00
-- url     : https://prove2.me/submissions/724a2731-7b7b-444c-a65b-f8d89ee41c87

import Mathlib
set_option autoImplicit false
theorem solution (a b cn cm p : Real) (ha : a ≤ cn * p) (hb : b ≤ cm * p) : a + b ≤ (cn + cm) * p := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
