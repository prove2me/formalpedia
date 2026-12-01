-- Prove2me | Theorems.hex_34.hex_6c.Thm_Kyprianou_Ch06_Bridges_labelLeSetMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.labelLeSetMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:57:35.761162+00:00
-- url     : https://prove2.me/theorems/346c66cb-830a-5264-8e46-1d374c0962b7
-- title:
--   Prior label set is measurable
-- statement:
--   The prior label set {r <= s} is measurable in the product excursion-mark space.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof strategy; measurability plumbing for canonical excursion prior restriction, parent e7998f18-0818-5f67-b047-547b64287644.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.labelLeSetMeasurableV2 (s : NNReal) : MeasurableSet ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) := by sorry
