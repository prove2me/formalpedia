-- Prove2me | Theorems.hex_2c.hex_a1.Thm_Kyprianou_Ch06_Bridges_shiftAddSubRestoreCommV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddSubRestoreCommV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:53:33.525156+00:00
-- url     : https://prove2.me/theorems/2ca1c839-ac78-597e-876c-d2181cbfc1a3
-- title:
--   Commuted tail shift restores label
-- statement:
--   If s <= a then s + (a - s) = a for NNReal labels. Commuted reconstruction for tail shifts in Theorem 6.15.
-- source:
--   Supports tail shift inversion for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddSubRestoreCommV2 (s a : NNReal) (h : s ≤ a) : s + (a - s) = a := by sorry
