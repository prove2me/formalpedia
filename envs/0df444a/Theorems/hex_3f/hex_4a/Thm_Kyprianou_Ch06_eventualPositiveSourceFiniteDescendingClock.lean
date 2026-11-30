-- Prove2me | Theorems.hex_3f.hex_4a.Thm_Kyprianou_Ch06_eventualPositiveSourceFiniteDescendingClock
-- name    : Kyprianou.Ch06.eventualPositiveSourceFiniteDescendingClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:54:47.688963+00:00
-- url     : https://prove2.me/theorems/3f4a3778-114c-51be-8eca-e8ea5a0c5c38
-- title:
--   Eventual strict positivity gives a finite descending local-time clock
-- statement:
--   If a real Levy source is eventually strictly positive almost surely, all contacts of its reflected negative process occur in a bounded time interval. Every admissible descending clock is therefore bounded almost surely.
-- source:
--   Kyprianou (2006), Exercise 6.5; finite descending ladder lifetime.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem eventualPositiveSourceFiniteDescendingClock {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (F : NNReal → MeasurableSpace Omega) (L : NNReal → Omega → NNReal)
    (hL : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) L)
    (hPos : ∀ᵐ w ∂P, ∃ b : NNReal, ∀ t > b, 0 < X t w) :
    ∀ᵐ w ∂P, ∃ a : NNReal, ∀ t : NNReal, L t w ≤ a := by
  sorry
end Kyprianou.Ch06
