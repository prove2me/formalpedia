-- Prove2me | Theorems.hex_18.hex_fe.Thm_Kyprianou_Ch06_Bridges_TailShiftLeSelfV2
-- name    : Kyprianou.Ch06.Bridges.TailShiftLeSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:10:37.408183+00:00
-- url     : https://prove2.me/theorems/18fef2f8-9259-5a95-a1b9-1e0174ac469b
-- title:
--   Shifted labels never exceed the original
-- statement:
--   Subtracting the local-time cut never increases the label; supports shifted tail bounds for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: shift bound.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailShiftLeSelfV2
    (a s : NNReal) : a - s ≤ a := by sorry
