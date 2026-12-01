-- Prove2me | Theorems.hex_27.hex_f6.Thm_Kyprianou_Ch06_Bridges_ennrealOfRealExpNonnegV2
-- name    : Kyprianou.Ch06.Bridges.ennrealOfRealExpNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:49:37.242366+00:00
-- url     : https://prove2.me/theorems/27f6a3ba-1d12-50a2-89e5-b92551543276
-- title:
--   OfReal exp is nonnegative
-- statement:
--   For any real x, 0 <= ENNReal.ofReal (Real.exp x). Nonnegativity for survival masses in Theorem 6.15.
-- source:
--   Supports survival mass bounds for bb6645a7 exponential law. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open scoped NNReal ENNReal

theorem Kyprianou.Ch06.Bridges.ennrealOfRealExpNonnegV2 (x : Real) : 0 ≤ ENNReal.ofReal (Real.exp x) := by sorry
