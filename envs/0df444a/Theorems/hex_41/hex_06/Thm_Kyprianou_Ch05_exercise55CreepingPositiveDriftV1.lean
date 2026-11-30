-- Prove2me | Theorems.hex_41.hex_06.Thm_Kyprianou_Ch05_exercise55CreepingPositiveDriftV1
-- name    : Kyprianou.Ch05.exercise55CreepingPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:37:05.919438+00:00
-- url     : https://prove2.me/theorems/4106611f-5bdd-443a-956b-2861574b650e
-- title:
--   Discounted continuous potential density for positive drift
-- statement:
--   For positive drift, prove the discounted creeping formula and a positive continuous potential density on the positive half-line with right boundary 1/d.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), creeping case reduction

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.exercise55CreepingPositiveDriftV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hd : 0 < d) :
      ∀ alpha : Real, 0 ≤ alpha →
        ∃ ualpha : Real → Real,
          ContinuousOn ualpha (Set.Ioi (0 : Real)) ∧
          (∀ x : Real, 0 < x → 0 < ualpha x) ∧
          ((U alpha).restrict (Set.Ioi (0 : Real)) =
            ((volume : Measure Real).restrict (Set.Ioi (0 : Real))).withDensity
               (fun x : Real => ENNReal.ofReal (ualpha x))) ∧
          (∀ x : Real, 0 < x →
            exponentialCreepingMoment P Y death alpha x =
              d * ualpha x) ∧
          Tendsto ualpha
            (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (1 / d)) := by sorry
