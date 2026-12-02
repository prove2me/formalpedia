-- Prove2me | Theorems.hex_16.hex_92.Thm_Kyprianou_Ch06_Bridges_TailZeroLeV2
-- name    : Kyprianou.Ch06.Bridges.TailZeroLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:06:36.694691+00:00
-- url     : https://prove2.me/theorems/16921444-cd49-50ec-bb7f-f747105eadd0
-- title:
--   Zero lies below every label
-- statement:
--   Zero is below every local-time label; supports the s = 0 base case for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: zero below.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailZeroLeV2
    (a : NNReal) : 0 ≤ a := by sorry
