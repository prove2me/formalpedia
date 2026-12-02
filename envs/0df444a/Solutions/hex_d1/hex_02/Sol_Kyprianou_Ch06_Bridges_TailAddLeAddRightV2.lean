-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailAddLeAddRightV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:15:52.617792+00:00
-- url     : https://prove2.me/submissions/526da751-7bf0-43f1-9709-991e8cef50f6

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a b s : NNReal) (h : a ≤ b) : a + s ≤ b + s := by
  gcongr
