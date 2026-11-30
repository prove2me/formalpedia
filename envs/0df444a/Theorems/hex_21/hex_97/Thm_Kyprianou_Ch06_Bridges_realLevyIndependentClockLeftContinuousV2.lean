-- Prove2me | Theorems.hex_21.hex_97.Thm_Kyprianou_Ch06_Bridges_realLevyIndependentClockLeftContinuousV2
-- name    : Kyprianou.Ch06.Bridges.realLevyIndependentClockLeftContinuousV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:07:19.484501+00:00
-- url     : https://prove2.me/theorems/21972f9a-1f54-59e0-bce9-f33e2128dab7
-- title:
--   Independent positive clocks are almost surely Lévy continuity times
-- statement:
--   At each positive deterministic time the bracketing sampled difference converges to zero by the fixed-time no-jump theorem. Independence transfers this measurable grid limit to the clock; existence of the left limit and right continuity identify that limit with the clock value.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Function.Floor
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- An independent positive random horizon is almost surely a continuity
time of the Lévy path. Countable bracketing grid differences avoid any
assumption of joint evaluation measurability on the full function space. -/
theorem Kyprianou.Ch06.Bridges.realLevyIndependentClockLeftContinuousV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e)
    (hpos : ∀ᵐ w ∂P, 0 < e w)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∀ᵐ w ∂P, ContinuousWithinAt (fun s => X s w) (Iio (e w)) (e w) := by
  sorry
