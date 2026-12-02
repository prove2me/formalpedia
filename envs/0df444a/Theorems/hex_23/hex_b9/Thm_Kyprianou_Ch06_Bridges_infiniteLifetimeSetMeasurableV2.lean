-- Prove2me | Theorems.hex_23.hex_b9.Thm_Kyprianou_Ch06_Bridges_infiniteLifetimeSetMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.infiniteLifetimeSetMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:10:22.300076+00:00
-- url     : https://prove2.me/theorems/23b9fd62-df82-5b4b-8c17-ca1ad979a345
-- title:
--   Infinite lifetime mark set measurability
-- statement:
--   The infinite-lifetime mark set is measurable given measurable lifetime; supports sigma-finite intensity with killing.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15 stopped regenerative measure; infinite mark set measurability.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.infiniteLifetimeSetMeasurableV2
    (h : Measurable Kyprianou.Ch06.excursionLifetimeV2) : MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = Top.top} := by sorry
