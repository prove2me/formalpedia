-- Prove2me | Theorems.hex_03.hex_c5.Thm_Kyprianou_Ch06_Bridges_ProdTailShiftInjOnInterV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailShiftInjOnInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:50:46.695388+00:00
-- url     : https://prove2.me/theorems/03c5aac8-dc1d-56a5-9d58-d5a203287f33
-- title:
--   Tail shift stays injective on a subcollection
-- statement:
--   Restricting the strict tail to a subcollection preserves injectivity of the shift; supports counting of shifted configurations for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: injectivity on intersection.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailShiftInjOnInterV2
    (E : Type) (s : NNReal) (A : Set (NNReal × E)) :
    Set.InjOn (fun a : NNReal × E => (a.1 - s, a.2)) (A ∩ {a | s < a.1}) := by sorry
