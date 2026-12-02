-- Prove2me | Theorems.hex_1e.hex_81.Thm_Kyprianou_Ch06_Bridges_ProdTailSubRestoreV2
-- name    : Kyprianou.Ch06.Bridges.ProdTailSubRestoreV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:37:23.52404+00:00
-- url     : https://prove2.me/theorems/1e814658-999d-5581-a1ba-9b6efdcbbb0f
-- title:
--   Tail shift restores generic label
-- statement:
--   Shifting a generic marked label down by s and back up restores it when s is below the label.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: generic restore step.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdTailSubRestoreV2
    (E : Type) (s : NNReal) (a : NNReal × E) (h : s ≤ a.1) : (a.1 - s) + s = a.1 := by sorry
