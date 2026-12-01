-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtAddLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:36:55.726222+00:00
-- url     : https://prove2.me/submissions/02f5097a-566e-4367-8f10-2c6f5865ff81

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (h : a < b) : c + a < c + b := by
  gcongr
