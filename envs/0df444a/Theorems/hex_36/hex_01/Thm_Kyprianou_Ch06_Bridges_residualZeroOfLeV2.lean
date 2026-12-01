-- Prove2me | Theorems.hex_36.hex_01.Thm_Kyprianou_Ch06_Bridges_residualZeroOfLeV2
-- name    : Kyprianou.Ch06.Bridges.residualZeroOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:01:40.437883+00:00
-- url     : https://prove2.me/theorems/3601a462-f954-5e4f-baad-7121d6a45a65
-- title:
--   Non-surviving residual is zero
-- statement:
--   When the cut lies beyond a finite lifetime, the tail residual collapses to zero; completes the surviving/non-surviving case split.
-- source:
--   Complements tailResidualLtIffV2 for Theorem 6.15 tail translation.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.residualZeroOfLeV2
    (life : WithTop NNReal) (s : NNReal)
    (hfin : life ≠ ⊤) (hle : life.untopD 0 ≤ s) :
    (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) = (0 : WithTop NNReal) := by sorry
