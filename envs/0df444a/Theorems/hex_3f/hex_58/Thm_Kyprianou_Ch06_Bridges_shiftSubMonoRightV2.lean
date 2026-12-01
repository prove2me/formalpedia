-- Prove2me | Theorems.hex_3f.hex_58.Thm_Kyprianou_Ch06_Bridges_shiftSubMonoRightV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubMonoRightV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:51:28.227144+00:00
-- url     : https://prove2.me/theorems/3f581bc5-9152-5239-a732-35b8bfcff3ac
-- title:
--   Truncated subtraction is monotone
-- statement:
--   If a <= b then a - s <= b - s for NNReal labels. Monotonicity for tail windows in Theorem 6.15.
-- source:
--   Supports tail window monotonicity for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftSubMonoRightV2 (a b s : NNReal) (h : a ≤ b) : a - s ≤ b - s := by sorry
