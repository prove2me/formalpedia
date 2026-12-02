-- Prove2me | Theorems.hex_2e.hex_cd.Thm_Kyprianou_Ch06_Bridges_ProdTailShiftInjectiveV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailShiftInjectiveV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:38:50.248725+00:00
-- url     : https://prove2.me/theorems/2ecd4ac9-ee5c-5f90-baa3-12ae0e622703
-- title:
--   Generic tail shift is injective above the cut
-- statement:
--   Generic marked labels strictly above the cut stay distinct after shifting down by s.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: generic injectivity unifying Nat and excursion versions.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailShiftInjectiveV2
    (E : Type) (s : NNReal) :
    Set.InjOn (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} := by sorry
