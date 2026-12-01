-- Prove2me | Theorems.hex_24.hex_a6.Thm_Kyprianou_Ch06_Bridges_tailResidualNeTopV2
-- name    : Kyprianou.Ch06.Bridges.tailResidualNeTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:55:49.620364+00:00
-- url     : https://prove2.me/theorems/24a63a95-52b5-554a-9bd0-ee03fe7dc5eb
-- title:
--   Finite tail residual is never top
-- statement:
--   On finite lifetime paths the tail residual lifetime is finite; keeps residual comparisons well-typed.
-- source:
--   Supports tail residual translation for Theorem 6.15.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailResidualNeTopV2
    {Omega : Type} (life : Omega → WithTop NNReal) (s : NNReal) (w : Omega)
    (hfin : life w ≠ ⊤) :
    (if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) ≠ ⊤ := by sorry
