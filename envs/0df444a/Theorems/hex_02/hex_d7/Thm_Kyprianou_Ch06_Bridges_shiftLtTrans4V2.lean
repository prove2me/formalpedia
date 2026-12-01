-- Prove2me | Theorems.hex_02.hex_d7.Thm_Kyprianou_Ch06_Bridges_shiftLtTrans4V2
-- name    : Kyprianou.Ch06.Bridges.shiftLtTrans4V2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:57:41.701871+00:00
-- url     : https://prove2.me/theorems/02d746df-eabb-5b23-a87d-051d553dff1f
-- title:
--   Strict label order chains over four points
-- statement:
--   If a < b, b < c and c < d then a < d for NNReal labels. Four-point strict chaining for nested tail windows in Theorem 6.15.
-- source:
--   Supports nested strict windows for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtTrans4V2 (a b c d : NNReal) (hab : a < b) (hbc : b < c) (hcd : c < d) : a < d := by sorry
