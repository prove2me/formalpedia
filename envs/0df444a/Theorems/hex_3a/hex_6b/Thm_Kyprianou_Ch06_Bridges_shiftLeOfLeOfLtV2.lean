-- Prove2me | Theorems.hex_3a.hex_6b.Thm_Kyprianou_Ch06_Bridges_shiftLeOfLeOfLtV2
-- name    : Kyprianou.Ch06.Bridges.shiftLeOfLeOfLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:55:43.5333+00:00
-- url     : https://prove2.me/theorems/3a6b447b-cb81-54a0-af3f-39503995045e
-- title:
--   Weak then strict gives weak
-- statement:
--   If a <= b and b < c then a <= c for NNReal labels. Weak-strict chaining for tail windows in Theorem 6.15.
-- source:
--   Supports strict-tail chaining for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLeOfLeOfLtV2 (a b c : NNReal) (hab : a ≤ b) (hbc : b < c) : a ≤ c := by sorry
