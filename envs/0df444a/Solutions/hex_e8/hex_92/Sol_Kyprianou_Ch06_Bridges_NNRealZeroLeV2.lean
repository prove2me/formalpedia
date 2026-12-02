-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.NNRealZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:57:24.233216+00:00
-- url     : https://prove2.me/submissions/efa63326-b959-4163-8232-3a48d2bfc028

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem solution (a : NNReal) : 0 ≤ a := by
  exact bot_le
