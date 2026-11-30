-- Prove2me | Theorems.hex_31.hex_2d.Thm_Kyprianou_Ch05_creepingNearZeroSupV1
-- name    : Kyprianou.Ch05.creepingNearZeroSupV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:14:05.439879+00:00
-- url     : https://prove2.me/theorems/312db316-a4e4-4a6b-b1ab-7e4cbf3330ee
-- title:
--   creepingNearZeroSupV1
-- statement:
--   Conditional on visiting a backward window, the remaining positive spatial gap is less than its width; regeneration bounds the creeping probability by the window probability times the supremum of creeping probabilities near zero.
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

theorem Kyprianou.Ch05.creepingNearZeroSupV1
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
    (∃ x : ℝ, 0 < x ∧ 0 < p x) →
      Tendsto (fun ε : ℝ => sSup (p '' Ioo (0 : ℝ) ε))
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1) := by sorry
