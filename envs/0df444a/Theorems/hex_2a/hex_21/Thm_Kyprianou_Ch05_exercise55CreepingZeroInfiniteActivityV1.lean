-- Prove2me | Theorems.hex_2a.hex_21.Thm_Kyprianou_Ch05_exercise55CreepingZeroInfiniteActivityV1
-- name    : Kyprianou.Ch05.exercise55CreepingZeroInfiniteActivityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:13:39.385123+00:00
-- url     : https://prove2.me/theorems/2a219d30-44fc-5871-80b2-7f8621c67473
-- title:
--   Discounted zero creeping for infinite activity and zero drift
-- statement:
--   For infinite activity and zero drift, Theorem 5.9 gives zero ordinary creeping probability at each positive level. The exponential weight on a null event has zero integral.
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

theorem Kyprianou.Ch05.exercise55CreepingZeroInfiniteActivityV1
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
    (hInfinite : Pi (Set.Ioi (0 : ℝ)) = ⊤)
    (hd : d = 0) :
    ∀ alpha x : ℝ, 0 ≤ alpha → 0 < x →
      exponentialCreepingMoment P Y death alpha x = 0 := by sorry
