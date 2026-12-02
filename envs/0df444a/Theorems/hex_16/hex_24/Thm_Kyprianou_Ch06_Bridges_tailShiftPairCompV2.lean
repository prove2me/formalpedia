-- Prove2me | Theorems.hex_16.hex_24.Thm_Kyprianou_Ch06_Bridges_tailShiftPairCompV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPairCompV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:03:36.194984+00:00
-- url     : https://prove2.me/theorems/1624e4f2-70d2-58c7-869d-7e8fcbe33d97
-- title:
--   Marked tail shifts compose by adding shifts
-- statement:
--   Two successive marked tail shifts equal one shift by the sum. Lifts the NNReal shift semigroup to marked points for strict-tail iteration in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; marked tail semigroup for part 1 e7998f18.

import Mathlib.Data.NNReal.Defs
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.tailShiftPairCompV2
    {beta : Type} (a : NNReal × beta) (s t : NNReal) :
    (((a.1 - s) - t, a.2) : NNReal × beta) = ((a.1 - (s + t), a.2) : NNReal × beta) := by sorry
