-- Prove2me | Theorems.hex_37.hex_f9.Thm_Kyprianou_Ch07_lateVisitsProbabilityLeInfiniteOccupationV2
-- name    : Kyprianou.Ch07.lateVisitsProbabilityLeInfiniteOccupationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:46:04.060393+00:00
-- url     : https://prove2.me/theorems/37f98a5a-851c-56d4-95e7-b074baa6a1be
-- title:
--   Kyprianou.Ch07.lateVisitsProbabilityLeInfiniteOccupationV2
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.lateVisitsProbabilityLeInfiniteOccupationV2 from oversized parent candidate 3b6ce245ace3403bcce659217b7e6f8e098dfeb95908b8f7f722683fb521595e.
-- source:
--   candidate-decomposition:4960abc4-2078-461b-8535-55469c320c36:3b6ce245ace3403bcce659217b7e6f8e098dfeb95908b8f7f722683fb521595e

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch07

theorem Kyprianou.Ch07.lateVisitsProbabilityLeInfiniteOccupationV2
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (a b : Real) (ha : 0 < a) (hab : a < b) :
    P {w | ∀ T : NNReal, ∃ t ≥ T, |X t w| < a} ≤
      P {w | occupationTime X b w = ⊤} := by sorry
