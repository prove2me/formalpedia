-- Prove2me | Theorems.hex_05.hex_c7.Thm_Kyprianou_Ch06_Bridges_ProdTailShiftRestorePairV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailShiftRestorePairV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:43:13.192178+00:00
-- url     : https://prove2.me/theorems/05c7728c-40f7-5829-9580-bcddfd2f6ad1
-- title:
--   Tail shift then add back restores the pair
-- statement:
--   On the strict tail, shifting a label down by s then adding s restores the original marked point; pair version of the label restoration for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: pair restoration.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailShiftRestorePairV2
    (E : Type) (s : NNReal) (a : NNReal × E) (h : s < a.1) :
    (((a.1 - s) + s, a.2) : NNReal × E) = a := by sorry
