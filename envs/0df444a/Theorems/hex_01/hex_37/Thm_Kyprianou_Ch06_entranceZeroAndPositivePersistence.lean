-- Prove2me | Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
-- name    : Kyprianou.Ch06.entranceZeroAndPositivePersistence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:31:03.854964+00:00
-- url     : https://prove2.me/theorems/0137fc3e-28ba-53a3-a7cd-9d9bcd323220
-- title:
--   Zero entrance time and positive persistence
-- statement:
--   A zero strictly positive entrance infimum is equivalent to arbitrarily small entrances, and failure of regularity implies positive probability of persistence outside the set for some positive time.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.Order.Field
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem entranceZeroAndPositivePersistence {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (B : Set Real) :
    (∀ w, firstEntranceTime X 0 B w=0 ↔
       ∀ d : NNReal, 0<d → ∃ t : NNReal, 0<t ∧ t<d ∧ X t w∈B) ∧
    (¬ IsRegularFor P X 0 B →
       ∃ d : NNReal, 0<d ∧ 0<P {w | ∀ t : NNReal, 0<t → t<d → X t w∉B}) := by
  sorry
end Kyprianou.Ch06
