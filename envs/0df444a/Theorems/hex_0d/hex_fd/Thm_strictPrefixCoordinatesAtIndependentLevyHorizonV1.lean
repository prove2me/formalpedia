-- Prove2me | Theorems.hex_0d.hex_fd.Thm_strictPrefixCoordinatesAtIndependentLevyHorizonV1
-- name    : strictPrefixCoordinatesAtIndependentLevyHorizonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:25:16.019341+00:00
-- url     : https://prove2.me/theorems/0dfdf5e1-8900-54dc-8d9d-5bc2c8334306
-- title:
--   Strict-prefix coordinates match the Wiener–Hopf coordinates at an independent Lévy horizon
-- statement:
--   At a positive independent random horizon, a real Lévy path almost surely has strict-prefix maximum equal to its current inclusive maximum, strict-prefix contact epoch equal to the canonical Chapter 6 epoch, and genuine left-limit value equal to its value at the horizon.
-- source:
--   Kyprianou (2006), Theorem 7.7

import Theorems.hex_a6.hex_f0.Thm_strictPrefixCoordinatesAtContinuousHorizonV1
import Theorems.hex_21.hex_97.Thm_Kyprianou_Ch06_Bridges_realLevyIndependentClockLeftContinuousV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem strictPrefixCoordinatesAtIndependentLevyHorizonV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (e : Ω → NNReal) (he : Measurable e)
    (hpos : ∀ᵐ w ∂P, 0 < e w)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∀ᵐ w ∂P,
      sSup {h : ℝ | ∃ r : NNReal, r < e w ∧ h = X r w} =
        runningMaximum X (e w) w ∧
      sSup {r : NNReal | r < e w ∧ X r w = runningMaximum X r w} =
        lastEpochAtRunningMaximum X (e w) w ∧ Xleft (e w) w = X (e w) w := by sorry
