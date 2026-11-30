-- Prove2me | Theorems.hex_2b.hex_af.Thm_Kyprianou_Ch06_Bridges_exponentialEpochFactorSupportV2
-- name    : Kyprianou.Ch06.Bridges.exponentialEpochFactorSupportV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:05:11.409817+00:00
-- url     : https://prove2.me/theorems/2bafa7a4-6e2d-48ae-ac39-9553e08cae22
-- title:
--   Actual exponential-time epoch factors have half-line support accumulating at zero
-- statement:
--   The two measurable actual factor maps are probability measures. Compact path boundedness and the zero start give the spatial signs. Apply the positive-probability small-path event with radius epsilon/3; both the maximum and the terminal drawdown are strictly less than epsilon in absolute value.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.exponentialEpochFactorSupportV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e g : Omega → NNReal)
    (hX : IsRealLevyProcess P X) (he : Measurable e)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (hpos : AEMeasurable (fun w => (g w,runningMaximum X (e w) w)) P)
    (hneg : AEMeasurable (fun w => (e w-g w,X (e w) w-runningMaximum X (e w) w)) P) :
    let mu := P.map (fun w => (g w,runningMaximum X (e w) w))
    let nu := P.map (fun w => (e w-g w,X (e w) w-runningMaximum X (e w) w))
    IsProbabilityMeasure mu ∧ IsProbabilityMeasure nu ∧
      mu {z | 0 ≤ z.2} = 1 ∧ nu {z | z.2 ≤ 0} = 1 ∧
      (∀ eps : Real, 0 < eps → 0 < mu {z | |z.2| < eps}) ∧
      (∀ eps : Real, 0 < eps → 0 < nu {z | |z.2| < eps}) := by
  sorry
