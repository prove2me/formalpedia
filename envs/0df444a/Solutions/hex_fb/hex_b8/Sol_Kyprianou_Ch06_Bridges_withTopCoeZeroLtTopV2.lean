-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeZeroLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:56:30.67565+00:00
-- url     : https://prove2.me/submissions/159b85e4-5dea-4f4f-bf43-b9b70cff8280

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution : ((0 : NNReal) : WithTop NNReal) < ⊤ := by
  exact WithTop.coe_lt_top 0
