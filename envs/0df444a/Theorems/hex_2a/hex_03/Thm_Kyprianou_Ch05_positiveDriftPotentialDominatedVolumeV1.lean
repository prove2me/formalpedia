-- Prove2me | Theorems.hex_2a.hex_03.Thm_Kyprianou_Ch05_positiveDriftPotentialDominatedVolumeV1
-- name    : Kyprianou.Ch05.positiveDriftPotentialDominatedVolumeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:45:41.904121+00:00
-- url     : https://prove2.me/theorems/2a0302b1-db17-48ce-81d0-cff05e51b4fd
-- title:
--   Positive drift bounds the potential by scaled Lebesgue measure
-- statement:
--   The potential of a killed subordinator with positive drift is bounded above by Lebesgue measure divided by the drift.
-- source:
--   Kyprianou (2006), Theorem 5.7 and Theorem 5.9

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveDriftPotentialDominatedVolumeV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta-eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hd : 0 < d)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U) :
    U 0 ≤ (ENNReal.ofReal d)⁻¹ • (volume : Measure Real) := by sorry
