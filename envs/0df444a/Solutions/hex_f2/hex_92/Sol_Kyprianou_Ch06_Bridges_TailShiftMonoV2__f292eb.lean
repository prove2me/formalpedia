-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailShiftMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:03:47.344503+00:00
-- url     : https://prove2.me/submissions/5e407f17-93f4-44cf-8816-dd08fee9ed04

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (s a b : NNReal) (h : a ≤ b) : a - s ≤ b - s := by
  exact tsub_le_tsub_right h s
