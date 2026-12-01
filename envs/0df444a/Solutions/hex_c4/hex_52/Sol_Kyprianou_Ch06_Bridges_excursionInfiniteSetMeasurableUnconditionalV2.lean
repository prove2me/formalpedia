-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableUnconditionalV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:26:26.559435+00:00
-- url     : https://prove2.me/submissions/b9d590fc-e332-4db5-8dcc-0e72ff7ec57b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_2c.hex_4f.Thm_Kyprianou_Ch06_Bridges_excursionInfiniteSetMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution :
    MeasurableSet {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} := by
  obtain ⟨hLife, _, _⟩ := Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  exact Bridges.excursionInfiniteSetMeasurableV2 hLife
