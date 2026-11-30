-- Prove2me | Theorems.hex_41.hex_8f.Thm_Kyprianou_Ch05_creepingProbabilityOccupationMeasureV1
-- name    : Kyprianou.Ch05.creepingProbabilityOccupationMeasureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:40:42.564224+00:00
-- url     : https://prove2.me/theorems/418fe47b-99ec-406c-af8a-a44190d696b0
-- title:
--   creepingProbabilityOccupationMeasureV1
-- statement:
--   The creeping mass density times Lebesgue measure equals drift times the killed potential measure on strictly positive levels, by uniqueness of the finite positive Laplace transforms.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingProbabilityOccupationMeasureV1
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
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (creepingProbability P Y death x)) =
      ENNReal.ofReal d • (U 0).restrict (Ioi 0) := by sorry
