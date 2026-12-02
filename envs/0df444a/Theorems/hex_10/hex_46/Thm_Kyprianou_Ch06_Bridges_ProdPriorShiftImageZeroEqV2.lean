-- Prove2me | Theorems.hex_10.hex_46.Thm_Kyprianou_Ch06_Bridges_ProdPriorShiftImageZeroEqV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorShiftImageZeroEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:35:56.645552+00:00
-- url     : https://prove2.me/theorems/104683ae-5527-5839-8efc-4c1b76c0dbce
-- title:
--   Prior shift image equals zero set
-- statement:
--   Shifting prior labels down by s gives exactly the zero-label set; equality completing prior collapse in strict-cut regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: combines ZeroV2 and ReverseV2.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorShiftImageZeroEqV2
    (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} = {b : NNReal × E | b.1 = 0} := by sorry
