-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:50:24.629722+00:00
-- url     : https://prove2.me/submissions/b138497f-cd5b-4b80-bccc-894ff8efa59a

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : ((0 : NNReal) : WithTop NNReal) ≤ ((a : NNReal) : WithTop NNReal) := by
  exact_mod_cast bot_le
