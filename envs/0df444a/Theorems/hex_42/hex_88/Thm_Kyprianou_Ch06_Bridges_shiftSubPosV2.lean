-- Prove2me | Theorems.hex_42.hex_88.Thm_Kyprianou_Ch06_Bridges_shiftSubPosV2
-- name    : Kyprianou.Ch06.Bridges.shiftSubPosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:51:28.17976+00:00
-- url     : https://prove2.me/theorems/42884d34-5414-5409-9e6f-26cb647416fe
-- title:
--   Tail shift label is positive
-- statement:
--   If s < a then 0 < a - s for NNReal labels. Positivity of shifted tail labels in Theorem 6.15.
-- source:
--   Supports tail map positivity for e7998f18 shifted labels r>s. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftSubPosV2 (s a : NNReal) (h : s < a) : 0 < a - s := by sorry
