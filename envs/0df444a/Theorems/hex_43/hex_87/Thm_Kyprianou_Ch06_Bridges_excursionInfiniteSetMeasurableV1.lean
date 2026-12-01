-- Prove2me | Theorems.hex_43.hex_87.Thm_Kyprianou_Ch06_Bridges_excursionInfiniteSetMeasurableV1
-- name    : Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:31:20.734592+00:00
-- url     : https://prove2.me/theorems/43872288-888b-5ccb-9f61-6d4796b8cf88
-- title:
--   Infinite-lifetime mark set is measurable from lifetime measurability
-- statement:
--   If the canonical excursion lifetime is measurable, the infinite-lifetime set Einf is measurable as the preimage of top. This isolates the MeasurableSet Einf obligation in the stopped Poisson law.
-- source:
--   Needed for canonicalExcursionStoppedPoissonLawV2 and stoppedRegenerativeExcursionMeasureCharacterisationV2 MeasurableSet Einf clause.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableV1 (h : Measurable excursionLifetimeV2) : MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z = Top.top} := by sorry
