-- Prove2me | solution 1 for Kyprianou.Ch05.creepingLeftUpperSemicontinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:13:51.366026+00:00
-- url     : https://prove2.me/submissions/2ee16865-51b9-41c9-ab00-7f901655d1ba

import Theorems.hex_3f.hex_75.Thm_Kyprianou_Ch05_killedBackwardWindowApproxV1
import Theorems.hex_4e.hex_18.Thm_Kyprianou_Ch05_creepingBoundedByBackwardWindowV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Use the decreasing backward-window approximation and bound each interior creeping event by the same window probability. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤) :
    let p := creepingProbability P Y death
    ∀ s : ℝ, 0 < s → ∀ c : ℝ, p s < c →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (s-δ) s, p t < c := by
  dsimp only
  intro x hx c hc
  obtain ⟨r,hr,hrx,hw⟩ := killedBackwardWindowApproxV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite x c hx hc
  refine ⟨x-r,sub_pos.mpr hrx,?_⟩
  intro y hy
  have hry : r ≤ y := by linarith [hy.1]
  exact (creepingBoundedByBackwardWindowV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite r y x hr hry hy.2).trans_lt hw
