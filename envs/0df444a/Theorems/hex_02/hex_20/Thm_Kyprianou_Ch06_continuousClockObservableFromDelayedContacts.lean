-- Prove2me | Theorems.hex_02.hex_20.Thm_Kyprianou_Ch06_continuousClockObservableFromDelayedContacts
-- name    : Kyprianou.Ch06.continuousClockObservableFromDelayedContacts
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:06:11.597701+00:00
-- url     : https://prove2.me/theorems/0220703e-9858-582e-b7cb-f371eeec5d3c
-- title:
--   Continuous local time is observable from delayed contact stopping times
-- statement:
--   For an admissible continuous regenerative local time and a right-continuous filtration in which the deterministic delayed maximum contact epochs are stopping times, each local time value has an observable version in the corresponding filtration sigma algebra. No compatibility assumption on the original clock filtration with the Lévy increments is imposed.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_7b.hex_95.Thm_Kyprianou_Ch06_observableDelayedMeshVarianceBound
import Theorems.hex_d3.hex_a1.Thm_Kyprianou_Ch06_observableVersionFromDiagonalRewardApproximation
import Theorems.hex_15.hex_83.Thm_Kyprianou_Ch06_continuousClockFiniteHorizonGeometricTail
import Theorems.hex_15.hex_cd.Thm_Kyprianou_Ch06_integrableOfGeometricGridTail
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousClockObservableFromDelayedContacts {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hG : IsFiltration G) (hGR : IsRightContinuousFiltration G)
    (hC : ∀ a : NNReal, IsStopTime G (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})))
    (r : NNReal) :
    ∃ V : Omega → NNReal, @Measurable Omega NNReal (G r) inferInstance V ∧
      V =ᵐ[P] L r := by
  sorry
end Kyprianou.Ch06
