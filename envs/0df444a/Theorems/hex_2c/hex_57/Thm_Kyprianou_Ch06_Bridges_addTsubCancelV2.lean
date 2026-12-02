-- Prove2me | Theorems.hex_2c.hex_57.Thm_Kyprianou_Ch06_Bridges_addTsubCancelV2
-- name    : Kyprianou.Ch06.Bridges.addTsubCancelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:33:17.845834+00:00
-- url     : https://prove2.me/theorems/2c5746e8-93c3-5ed1-800c-f4867ed19ce7
-- title:
--   Adding back a subtracted label restores it
-- statement:
--   Shifting a surviving label down then back up restores it, in the other addition order. Used to invert the tail map in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: commuted tail inversion. Small step toward e7998f18.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.addTsubCancelV2 (s a : NNReal) (h : s ≤ a) : s + (a - s) = a := by sorry
