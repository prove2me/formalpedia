-- Prove2me | Theorems.hex_01.hex_92.Thm_Kyprianou_Ch06_Bridges_tailLabelGtMeasurableSetV2
-- name    : Kyprianou.Ch06.Bridges.tailLabelGtMeasurableSetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:03:56.732646+00:00
-- url     : https://prove2.me/theorems/0192aa77-30af-55d7-9027-e153c683c651
-- title:
--   Tail label set measurability
-- statement:
--   The strict tail label set is measurable; supports shifted tail restriction for regeneration.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 strict-tail regeneration; tail set measurability.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.tailLabelGtMeasurableSetV2
    (s : NNReal) : MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} := by sorry
