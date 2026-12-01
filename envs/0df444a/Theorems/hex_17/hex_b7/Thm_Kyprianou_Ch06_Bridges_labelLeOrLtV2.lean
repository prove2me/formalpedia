-- Prove2me | Theorems.hex_17.hex_b7.Thm_Kyprianou_Ch06_Bridges_labelLeOrLtV2
-- name    : Kyprianou.Ch06.Bridges.labelLeOrLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:01:40.475757+00:00
-- url     : https://prove2.me/theorems/17b7a196-807d-58cd-8fb7-ab887e479ebf
-- title:
--   Every label lies in prior or tail
-- statement:
--   A case split placing each excursion label on the prior side or the strict-tail side; used for prior/tail partition arguments.
-- source:
--   Supports e7998f18 prior/tail case analysis.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.labelLeOrLtV2
    (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) :
    a.1 ≤ s ∨ s < a.1 := by sorry
