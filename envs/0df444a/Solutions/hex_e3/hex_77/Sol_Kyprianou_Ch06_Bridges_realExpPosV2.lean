-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.realExpPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:47:43.078601+00:00
-- url     : https://prove2.me/submissions/a0720d64-b9e9-45bb-8e55-880d8f3379e0

import Mathlib
set_option autoImplicit false

theorem solution (x : Real) : 0 < Real.exp x := by
  exact Real.exp_pos x
