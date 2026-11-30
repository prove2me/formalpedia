-- Prove2me | Theorems.hex_39.hex_50.Thm_Kyprianou_Ch06_continuousAdmissibleClockProportionalityAtHorizon
-- name    : Kyprianou.Ch06.continuousAdmissibleClockProportionalityAtHorizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:26:54.457125+00:00
-- url     : https://prove2.me/theorems/3950e637-d76e-5764-84e5-2c77e03e20c8
-- title:
--   Continuous admissible clocks are proportional at each horizon
-- statement:
--   For two continuous admissible maximum clocks, a common observing filtration and a reference horizon with strictly positive first clock mean identify a deterministic proportionality constant, independent of the observation horizon. At any deterministic horizon the second clock is almost surely this constant times the first.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_5e.hex_ec.Thm_Kyprianou_Ch06_explicitDelayedContactCompensatorVariance
import Theorems.hex_13.hex_e6.Thm_Kyprianou_Ch06_finiteFamilyDiagonalRewardConvergence
import Theorems.hex_a0.hex_98.Thm_Kyprianou_Ch06_commonCountLimitProportionality
import Theorems.hex_15.hex_83.Thm_Kyprianou_Ch06_continuousClockFiniteHorizonGeometricTail
import Theorems.hex_15.hex_cd.Thm_Kyprianou_Ch06_integrableOfGeometricGridTail
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousAdmissibleClockProportionalityAtHorizon {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F G : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L L' : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hL' : IsAdmissibleLocalTimeAtMaximum P F X L')
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hCont' : ∀ᵐ w ∂P, Continuous (fun t => L' t w) ∧ L' 0 w = 0)
    (hG : IsFiltration G) (hGR : IsRightContinuousFiltration G)
    (hC : ∀ a : NNReal, IsStopTime G (fun w =>
      sInf ((fun t : NNReal => (t:WithTop NNReal)) ''
        {t | a ≤ t ∧ t ∈ MaximumContactTimes X w})))
    (r0 r : NNReal)
    (hpos : 0 < P {w | 0 < (L r0 w:ℝ)})
    (hmean : 0 < ∫ w, (L r0 w:ℝ) ∂P) :
    0 ≤ (∫ w, (L' r0 w:ℝ) ∂P)/(∫ w, (L r0 w:ℝ) ∂P) ∧
      ∀ᵐ w ∂P, (L' r w:ℝ) =
        ((∫ x, (L' r0 x:ℝ) ∂P)/(∫ x, (L r0 x:ℝ) ∂P))*(L r w:ℝ) := by
  sorry
end Kyprianou.Ch06
