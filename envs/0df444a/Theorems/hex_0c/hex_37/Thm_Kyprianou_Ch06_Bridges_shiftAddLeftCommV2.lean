-- Prove2me | Theorems.hex_0c.hex_37.Thm_Kyprianou_Ch06_Bridges_shiftAddLeftCommV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddLeftCommV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:18:19.982157+00:00
-- url     : https://prove2.me/theorems/0c375cae-3fb7-5fa1-ba2e-8d6f40c6d9a6
-- title:
--   Shift addition left commutes
-- statement:
--   a + (b + c) = b + (a + c) for NNReal labels. Reorders two-step tail shifts in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: reorder successive thresholds. Needed for Theorem 6.15 plan 0398e7da consistency.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddLeftCommV2 (a b c : NNReal) : a + (b + c) = b + (a + c) := by sorry
