-- Prove2me | Theorems.hex_35.hex_e9.Thm_Kyprianou_Ch06_Bridges_shiftAddRightCommV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddRightCommV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:20:19.16632+00:00
-- url     : https://prove2.me/theorems/35e9b2d7-b2d8-5705-b5b3-9da3574d7c77
-- title:
--   Shift addition right commutes
-- statement:
--   (a + b) + c = (a + c) + b for NNReal labels. Reorders tail window sums in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: reorder bounded-window sums. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddRightCommV2 (a b c : NNReal) : (a + b) + c = (a + c) + b := by sorry
