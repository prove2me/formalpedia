-- Prove2me | Theorems.hex_36.hex_9e.Thm_Kyprianou_Ch05_killedPotentialRestrictedPositiveEqV1
-- name    : Kyprianou.Ch05.killedPotentialRestrictedPositiveEqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:49:27.870349+00:00
-- url     : https://prove2.me/theorems/369e3181-f95a-4b9a-8002-d5089beecc2d
-- title:
--   killedPotentialRestrictedPositiveEqV1
-- statement:
--   The potential charges neither the negative half-line nor zero under infinite activity, so restriction to strictly positive levels leaves it unchanged.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedPotentialRestrictedPositiveEqV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U) :
    (U 0).restrict (Ioi 0) = U 0 := by sorry
