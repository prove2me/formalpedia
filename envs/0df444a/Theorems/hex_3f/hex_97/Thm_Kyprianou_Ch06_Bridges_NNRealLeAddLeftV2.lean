-- Prove2me | Theorems.hex_3f.hex_97.Thm_Kyprianou_Ch06_Bridges_NNRealLeAddLeftV2
-- name    : Kyprianou.Ch06.Bridges.NNRealLeAddLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T15:05:55.274862+00:00
-- url     : https://prove2.me/theorems/3f97283d-3af6-51b4-847e-ea3db561f499
-- title:
--   Label is bounded by right-added sum
-- statement:
--   For nonnegative labels, a is bounded by b+a; used to keep prior labels below shifted tails.
-- source:
--   Kyprianou (2006), Chapter 6 excursion label arithmetic; supporting strict-tail regeneration e7998f18.

import Mathlib.Data.NNReal.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.NNRealLeAddLeftV2 (a b : NNReal) : a ≤ b + a := by sorry
