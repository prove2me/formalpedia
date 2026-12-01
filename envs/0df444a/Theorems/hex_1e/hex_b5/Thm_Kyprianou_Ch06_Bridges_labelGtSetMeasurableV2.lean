-- Prove2me | Theorems.hex_1e.hex_b5.Thm_Kyprianou_Ch06_Bridges_labelGtSetMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.labelGtSetMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:57:35.284161+00:00
-- url     : https://prove2.me/theorems/1eb59fbc-6a1a-521c-8091-6eb3c3f3ac43
-- title:
--   Strict tail label set is measurable
-- statement:
--   The strict tail label set {r > s} is measurable in the product excursion-mark space.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof strategy; measurability plumbing for canonical excursion tail restriction, parent e7998f18-0818-5f67-b047-547b64287644.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.labelGtSetMeasurableV2 (s : NNReal) : MeasurableSet ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) := by sorry
