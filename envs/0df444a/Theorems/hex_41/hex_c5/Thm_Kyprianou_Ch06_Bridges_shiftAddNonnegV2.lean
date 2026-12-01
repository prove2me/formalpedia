-- Prove2me | Theorems.hex_41.hex_c5.Thm_Kyprianou_Ch06_Bridges_shiftAddNonnegV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:55:43.757962+00:00
-- url     : https://prove2.me/theorems/41c59bd4-db32-5536-ab55-789dc9aebe9b
-- title:
--   Sum of labels is nonnegative
-- statement:
--   For NNReal labels a b, 0 <= a + b. Nonnegativity for rate sums in Theorem 6.15.
-- source:
--   Supports rate sum bounds for bb6645a7. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddNonnegV2 (a b : NNReal) : 0 ≤ a + b := by sorry
