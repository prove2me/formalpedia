-- Prove2me | Theorems.hex_15.hex_eb.Thm_killedSubordinatorCreepingIffPositiveDriftAllActivitiesV1
-- name    : killedSubordinatorCreepingIffPositiveDriftAllActivitiesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:44:17.985275+00:00
-- url     : https://prove2.me/theorems/15eb8fc8-ff8a-5982-ab01-f01cee22cc70
-- title:
--   Creeping and positive drift for every independently killed subordinator
-- statement:
--   For a killed subordinator with its genuine Lévy triplet, the probability of reaching a positive level with zero overshoot at its first strict crossing is positive exactly when its drift is positive. This includes finite and infinite jump activity as well as zero or positive killing rates.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Theorems.hex_55.hex_5b.Thm_Kyprianou_Ch05_creepingDiscountKernelV1
import Theorems.hex_00.hex_9d.Thm_Kyprianou_Ch05_unkilledCreepingMomentPathKernelV1
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_0c.hex_09.Thm_Kyprianou_Ch05_WorkerF_killedLeftLimitVersionExists
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch05_exercise55CreepingPositiveDriftV1
import Theorems.hex_82.hex_24.Thm_Kyprianou_Ch05_exercise55CreepingZeroFiniteActivityV1
import Theorems.hex_2a.hex_21.Thm_Kyprianou_Ch05_exercise55CreepingZeroInfiniteActivityV1
import Mathlib.Tactic.Linarith
import Theorems.hex_4d.hex_45.Thm_Kyprianou_Ch05_killedSubordinatorUnkillV1
import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem killedSubordinatorCreepingIffPositiveDriftAllActivitiesV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death η)
    (hTriplet : IsKilledLaplaceTriplet η d Pi Φ)
    (hLaplaceLaw : ∀ (t : NNReal) (θ : ℝ), 0 ≤ θ →
        (∫ w, Real.exp (-θ * Y t w) ∂P) = Real.exp (-(t : ℝ) * (Φ θ - η)))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t)
    (x : ℝ) (hx : 0 < x) :
    0 < creepingProbability P Y death x ↔ 0 < d := by sorry
