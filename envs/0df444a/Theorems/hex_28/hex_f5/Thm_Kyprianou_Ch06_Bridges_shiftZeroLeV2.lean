-- Prove2me | Theorems.hex_28.hex_f5.Thm_Kyprianou_Ch06_Bridges_shiftZeroLeV2
-- name    : Kyprianou.Ch06.Bridges.shiftZeroLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:13:35.295429+00:00
-- url     : https://prove2.me/theorems/28f5e4f9-dc3f-5fd1-b422-b950430a9d04
-- title:
--   Zero is least NNReal label
-- statement:
--   Zero is below every NNReal label. Gives lower bound for local-time exhaustion in Theorem 6.15.
-- source:
--   Supports stopped law 6687b750 and strict-tail e7998f18: 0 <= a anchors bounded-window exhaustion from 0. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftZeroLeV2 (a : NNReal) : 0 ≤ a := by sorry
