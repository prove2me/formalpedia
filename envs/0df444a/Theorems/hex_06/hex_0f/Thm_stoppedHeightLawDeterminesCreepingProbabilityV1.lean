-- Prove2me | Theorems.hex_06.hex_0f.Thm_stoppedHeightLawDeterminesCreepingProbabilityV1
-- name    : stoppedHeightLawDeterminesCreepingProbabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:32.132277+00:00
-- url     : https://prove2.me/theorems/060f859a-6a8d-5f21-8378-7d5361bea78e
-- title:
--   The stopped height law determines creeping probability
-- statement:
--   Two height processes with the same lifetime and stopped-height law have equal creeping probabilities under the stated initial and right-continuity conditions.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Mathlib
import Theorems.hex_e1.hex_10.Thm_Kyprianou_Ch04_exercise49RationalClockEqV3
import Theorems.hex_39.hex_25.Thm_Kyprianou_Ch04_exercise49RationalClockMeasurableV3
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem stoppedHeightLawDeterminesCreepingProbabilityV1
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω')
    (H : NNReal → Ω → NNReal) (H' : NNReal → Ω' → NNReal)
    (D : Ω → WithTop NNReal) (D' : Ω' → WithTop NNReal) (x : ℝ) (hx : 0 < x)
    (hInit : ∀ᵐ w ∂P, (0 : WithTop NNReal) < D w → (H 0 w : ℝ) ≤ x)
    (hInit' : ∀ᵐ w ∂P', (0 : WithTop NNReal) < D' w → (H' 0 w : ℝ) ≤ x)
    (hRc : ∀ᵐ w ∂P, ∀ t : NNReal, (t : WithTop NNReal) < D w →
      ContinuousWithinAt (fun u => H u w) (Ici t) t)
    (hRc' : ∀ᵐ w ∂P', ∀ t : NNReal, (t : WithTop NNReal) < D' w →
      ContinuousWithinAt (fun u => H' u w) (Ici t) t) :
    let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      (H t w : WithTop NNReal) else ⊤)
    let K' := fun w => (D' w,fun t : NNReal => if (t : WithTop NNReal) < D' w then
      (H' t w : WithTop NNReal) else ⊤)
    Measurable K → Measurable K' → P.map K = P'.map K' →
    creepingProbability P (fun t w => (H t w : ℝ)) D x =
      creepingProbability P' (fun t w => (H' t w : ℝ)) D' x := by sorry
