-- Prove2me | Theorems.hex_37.hex_73.Thm_Kyprianou_Ch06_Bridges_shiftZeroAddLeAddV2
-- name    : Kyprianou.Ch06.Bridges.shiftZeroAddLeAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:26:37.707237+00:00
-- url     : https://prove2.me/theorems/3773bba5-dc10-5862-8012-9e184c4c1f79
-- title:
--   Zero prefix sum below general sum
-- statement:
--   0 + s <= t + s for NNReal labels. Lifts 0 <= t through right addition for Theorem 6.15.
-- source:
--   Supports 6687b750: zero-base comparison for exhaustion. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftZeroAddLeAddV2 (s t : NNReal) : 0 + s ≤ t + s := by sorry
