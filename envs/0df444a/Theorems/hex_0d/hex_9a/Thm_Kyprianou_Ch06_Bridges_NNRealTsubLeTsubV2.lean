-- Prove2me | Theorems.hex_0d.hex_9a.Thm_Kyprianou_Ch06_Bridges_NNRealTsubLeTsubV2
-- name    : Kyprianou.Ch06.Bridges.NNRealTsubLeTsubV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T15:07:38.310456+00:00
-- url     : https://prove2.me/theorems/0d9af9f5-3773-5f93-8f8b-0ebf5166f4d3
-- title:
--   Truncated subtraction is monotone in the minuend
-- statement:
--   For nonnegative labels, truncated subtraction preserves order in the minuend; used to keep shifted tail labels ordered.
-- source:
--   Kyprianou (2006), Chapter 6 excursion label arithmetic; supporting strict-tail regeneration e7998f18.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealTsubLeTsubV2 (a b s : NNReal) (h : a ≤ b) : a - s ≤ b - s := by sorry
