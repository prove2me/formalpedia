-- Prove2me | Theorems.hex_3f.hex_75.Thm_Kyprianou_Ch05_killedBackwardWindowApproxV1
-- name    : Kyprianou.Ch05.killedBackwardWindowApproxV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:12:03.875111+00:00
-- url     : https://prove2.me/theorems/3f752db5-9812-4686-afe7-acffe899a20e
-- title:
--   killedBackwardWindowApproxV1
-- statement:
--   The countable decreasing backward-window events are null measurable, and their intersection is almost surely contained in exact creeping. Continuity from above gives a window with probability below any strict upper bound on the creeping probability.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.killedBackwardWindowApproxV1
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
    (x c : ℝ) (hx : 0 < x) (hc : creepingProbability P Y death x < c) :
    ∃ r : ℝ, 0 < r ∧ r < x ∧
      (P {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x}).toReal < c := by sorry
