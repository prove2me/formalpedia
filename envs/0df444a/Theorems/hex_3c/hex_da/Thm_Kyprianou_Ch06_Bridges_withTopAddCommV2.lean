-- Prove2me | Theorems.hex_3c.hex_da.Thm_Kyprianou_Ch06_Bridges_withTopAddCommV2
-- name    : Kyprianou.Ch06.Bridges.withTopAddCommV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:49:21.842385+00:00
-- url     : https://prove2.me/theorems/3cda47c7-91fd-571f-bdca-1a06bf608684
-- title:
--   WithTop NNReal addition commutes
-- statement:
--   WithTop NNReal addition is commutative.
-- source:
--   Supports commuting surviving local-time sums in Kyprianou.Ch06.Bridges.canonicalExcursionStrictTailRegenerationV2 (e7998f18) for Theorem 6.15.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.withTopAddCommV2 (a b : WithTop NNReal) : a + b = b + a := by sorry
