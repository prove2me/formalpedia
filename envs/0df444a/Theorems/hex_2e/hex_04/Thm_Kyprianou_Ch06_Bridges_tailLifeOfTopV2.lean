-- Prove2me | Theorems.hex_2e.hex_04.Thm_Kyprianou_Ch06_Bridges_tailLifeOfTopV2
-- name    : Kyprianou.Ch06.Bridges.tailLifeOfTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:30:47.364743+00:00
-- url     : https://prove2.me/theorems/2e04374e-a0b5-5851-bfd8-e7a252204dc6
-- title:
--   Tail residual lifetime is infinite when life is infinite
-- statement:
--   The tail residual lifetime retains infinity when total local time is infinite.
-- source:
--   Handles the infinite-lifetime branch of strict-tail regeneration for Theorem 6.15.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailLifeOfTopV2
    (life : WithTop NNReal) (s : NNReal)
    (h : life = ⊤) :
    (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) = ⊤ := by sorry
