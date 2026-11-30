-- Prove2me | Theorems.hex_1a.hex_7d.Thm_Kyprianou_Ch05_creepingWindowRegenerationBoundV1
-- name    : Kyprianou.Ch05.creepingWindowRegenerationBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:41:57.862227+00:00
-- url     : https://prove2.me/theorems/1a7d8f72-c0f6-401a-a37b-859ca1b00f68
-- title:
--   creepingWindowRegenerationBoundV1
-- statement:
--   Every upper creeping path belongs to the lower marked window. The residual positive spatial gap is less than epsilon, so regeneration bounds its probability by the backward-window mass times the local supremum.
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

theorem Kyprianou.Ch05.creepingWindowRegenerationBoundV1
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
    (r x ε : ℝ) (hr : 0 < r) (hrx : r < x) (hε : 0 < ε) (hgap : x-r < ε) :
    creepingProbability P Y death x ≤
      (P {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x}).toReal *
        sSup (creepingProbability P Y death '' Ioo (0 : ℝ) ε) := by sorry
