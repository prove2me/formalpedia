-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftMulNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:48:00.338959+00:00
-- url     : https://prove2.me/submissions/0b51eda9-f3ed-451b-97f3-df0933c7b352

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) : 0 ≤ a * b := by
  exact bot_le
