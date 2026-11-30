-- Prove2me | Theorems.hex_2e.hex_44.Thm_Kyprianou_Ch05_killedPassageMassBalanceV1
-- name    : Kyprianou.Ch05.killedPassageMassBalanceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:54:28.332594+00:00
-- url     : https://prove2.me/theorems/2e44a106-8fad-49db-8924-20397fc0749d
-- title:
--   killedPassageMassBalanceV1
-- statement:
--   Finite passage plus killing before passage partitions total probability: for positive killing use the tail formula and the total potential mass, and for zero killing use almost-sure passage.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.killedPassageMassBalanceV1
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
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (x : ℝ) (hx : 0 ≤ x) :
    P {w | PassageFinite Y death x w} + ENNReal.ofReal eta * U 0 (Iic x) = 1 := by sorry
