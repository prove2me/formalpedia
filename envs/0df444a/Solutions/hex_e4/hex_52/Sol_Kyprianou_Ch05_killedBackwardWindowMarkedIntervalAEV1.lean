-- Prove2me | solution 1 for Kyprianou.Ch05.killedBackwardWindowMarkedIntervalAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:26:14.487631+00:00
-- url     : https://prove2.me/submissions/6b21705e-0f0f-4e2c-aea5-0d07375f9cbc

import Theorems.hex_cc.hex_4e.Thm_Kyprianou_Ch05_killedBackwardWindowMarkedAEV1
import Theorems.hex_09.hex_6c.Thm_Kyprianou_Ch05_killedPassageBoundaryAEV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Use the marked-window equivalence and nonnegative overshoot to include the lower endpoint in the stopped mark. -/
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
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (r x : ℝ) (hr : 0 < r) :
    {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x} =ᵐ[P]
      {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ Ico r x} := by
  have he := killedBackwardWindowMarkedAEV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite r x hr
  have hb := killedPassageBoundaryAEV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft r hr
  refine he.trans ?_
  filter_upwards [hb] with w hw
  apply propext
  constructor
  · intro h
    refine ⟨h.1,?_,h.2⟩
    have hn := (hw h.1).1
    unfold passageOvershoot at hn
    exact sub_nonneg.mp hn
  · intro h
    exact ⟨h.1,h.2.2⟩
