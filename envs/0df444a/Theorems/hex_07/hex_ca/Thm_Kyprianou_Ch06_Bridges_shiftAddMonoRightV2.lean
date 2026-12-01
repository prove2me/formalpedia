-- Prove2me | Theorems.hex_07.hex_ca.Thm_Kyprianou_Ch06_Bridges_shiftAddMonoRightV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddMonoRightV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:13:35.532424+00:00
-- url     : https://prove2.me/theorems/07ca2c7a-343d-5d56-8f41-62bf08bd23a2
-- title:
--   Shift addition is right monotone
-- statement:
--   Adding a fixed suffix preserves NNReal order. Gives monotonicity of shifted tail bounds for Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 and 6687b750: a <= b implies a + c <= b + c for translating bounded windows. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddMonoRightV2 (a b c : NNReal) (h : a ≤ b) : a + c ≤ b + c := by sorry
