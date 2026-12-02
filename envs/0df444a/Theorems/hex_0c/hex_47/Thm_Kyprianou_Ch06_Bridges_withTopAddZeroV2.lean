-- Prove2me | Theorems.hex_0c.hex_47.Thm_Kyprianou_Ch06_Bridges_withTopAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.withTopAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:52:31.100741+00:00
-- url     : https://prove2.me/theorems/0c4722fc-180b-5c24-9c5e-e35eed5d40a0
-- title:
--   WithTop zero is right identity
-- statement:
--   Any WithTop NNReal element plus zero equals that element.
-- source:
--   Supports zero-base surviving sums in Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2 (e7998f18) for Theorem 6.15.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.withTopAddZeroV2 (a : WithTop NNReal) : a + 0 = a := by sorry
