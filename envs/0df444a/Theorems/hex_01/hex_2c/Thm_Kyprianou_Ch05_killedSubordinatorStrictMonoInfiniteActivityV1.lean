-- Prove2me | Theorems.hex_01.hex_2c.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoInfiniteActivityV1
-- name    : Kyprianou.Ch05.killedSubordinatorStrictMonoInfiniteActivityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:11:31.881938+00:00
-- url     : https://prove2.me/theorems/012cc8f6-f0aa-4118-996d-74b54a98e717
-- title:
--   killedSubordinatorStrictMonoInfiniteActivityV1
-- statement:
--   Stationary increments and fixed-time atomlessness give strict increase between deterministic times. Intersect the countable rational-pair events and use monotonicity plus density to obtain strict increase at all times.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedSubordinatorStrictMonoInfiniteActivityV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤) :
    ∀ᵐ w ∂P, StrictMono (fun t : NNReal => Y t w) := by sorry
