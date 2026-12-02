-- Prove2me | Theorems.hex_45.hex_40.Thm_Kyprianou_Ch06_Bridges_TailAddLeAddLeftV2
-- name    : Kyprianou.Ch06.Bridges.TailAddLeAddLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:17:58.299624+00:00
-- url     : https://prove2.me/theorems/4540b644-c79a-52a1-bb00-c85a1385fb50
-- title:
--   Left adding cut preserves label order
-- statement:
--   Left-adding the same local-time cut preserves label order; twin of TailAddLeAddRightV2 for shifted sum comparisons in strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: addition monotonicity.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailAddLeAddLeftV2
    (a b s : NNReal) (h : a ≤ b) : s + a ≤ s + b := by sorry
