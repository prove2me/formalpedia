-- Prove2me | Theorems.hex_34.hex_f2.Thm_Kyprianou_Ch06_Bridges_ProdTailShiftImagePosV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailShiftImagePosV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:35:56.579618+00:00
-- url     : https://prove2.me/theorems/34f2270c-4a18-505c-b205-484d04d9cd84
-- title:
--   Shifted tail lands on positive labels
-- statement:
--   Shifting tail labels down by s keeps them strictly positive, so the shifted tail configuration stays simple.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: positivity of shifted tail image.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailShiftImagePosV2
    (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} ⊆ {b : NNReal × E | 0 < b.1} := by sorry
