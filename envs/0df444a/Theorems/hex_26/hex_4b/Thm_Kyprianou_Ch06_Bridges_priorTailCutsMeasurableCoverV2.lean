-- Prove2me | Theorems.hex_26.hex_4b.Thm_Kyprianou_Ch06_Bridges_priorTailCutsMeasurableCoverV2
-- name    : Kyprianou.Ch06.Bridges.priorTailCutsMeasurableCoverV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:40:38.333993+00:00
-- url     : https://prove2.me/theorems/264be698-9ae6-50e6-abab-26f30bfc0199
-- title:
--   Prior and tail label cuts are measurable and cover all excursion marks
-- statement:
--   For a fixed local-time level s, the prior label set {r <= s} and strict tail set {r > s} in the excursion-mark space are both measurable, and together they cover the whole space. The measurability isolates the cylinder observables used in strict-tail regeneration, and the covering shows the strict cut assigns every excursion to past or future with no gap. Needed for parent e7998f18 pi-lambda extension.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa and two-child architecture efec16bd. Measurability plus covering step for parent e7998f18-0818-5f67-b047-547b64287644. Reuses shifted-pair measurability cc56a8b1, exact disjointness 08973826 and canonical projections 98830390.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorTailCutsMeasurableCoverV2 (s : NNReal) : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∧ MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} ∧ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := by sorry
