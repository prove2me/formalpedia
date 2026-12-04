-- Prove2me | Theorems.hex_44.hex_ad.Thm_actualAliveLadderPrefixHasExactRealLeftCoordinatesV1
-- name    : actualAliveLadderPrefixHasExactRealLeftCoordinatesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:13:07.780477+00:00
-- url     : https://prove2.me/theorems/44ad6d50-f374-57cc-88be-eb06db7f23c8
-- title:
--   Every living actual ladder prefix preserves the exact real left coordinates
-- statement:
--   On a surviving actual ladder prefix both real coordinates can be represented by right-continuous monotone paths with the exact original left inverse time and height on earlier living labels.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_27.hex_66.Thm_actualInverseClockRealLeftLimitEqualsExistingClockLeftV1
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem actualAliveLadderPrefixHasExactRealLeftCoordinatesV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hPath : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t=0 ∨ ∃ a : ℝ,Tendsto (fun u => X u w) (𝓝[<] t) (𝓝 a)))
    (h0 : inverseLocalTime L 0 w = (0:WithTop NNReal))
    (hX0 : X 0 w = 0) (hM : ∀ t, 0 ≤ runningMaximum X t w)
    (b : NNReal)
    (hB : (b:WithTop NNReal) < sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)) :
    let f (t : NNReal) : ℝ := ((inverseLocalTime L (min t b) w).untopD 0:NNReal)
    let g (t : NNReal) : ℝ :=
      ((runningMaximum X ((inverseLocalTime L (min t b) w).untopD 0) w).toNNReal:ℝ)
    Monotone f ∧ Monotone g ∧ g 0 = 0 ∧
    (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    (∀ t, ContinuousWithinAt g (Ici t) t) ∧
    (∀ s : NNReal, 0 < s → s ≤ b →
      Function.leftLim f s = ((inverseLocalTimeLeft L s w).untopD 0:NNReal) ∧
      Function.leftLim g s =
        sSup {z : ℝ | ∃ r < s, z = runningMaximum X ((inverseLocalTime L r w).untopD 0) w}) := by sorry
