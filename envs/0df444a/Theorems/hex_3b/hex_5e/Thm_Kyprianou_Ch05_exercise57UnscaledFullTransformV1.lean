-- Prove2me | Theorems.hex_3b.hex_5e.Thm_Kyprianou_Ch05_exercise57UnscaledFullTransformV1
-- name    : Kyprianou.Ch05.exercise57UnscaledFullTransformV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:11:18.751078+00:00
-- url     : https://prove2.me/theorems/3b5ebf8e-0c07-55a0-9b2e-81489bb9096c
-- title:
--   The unscaled full first-passage transform including continuous crossings
-- statement:
--   The unscaled full first-passage transform including continuous crossings
-- source:
--   Kyprianou (2006), Exercise 5.7(ii)

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.exercise57UnscaledFullTransformV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (q beta gamma : Real) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) (hq : gamma < q) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x)*
      jointFirstPassageMoment P Y Yleft death beta gamma x false) =
      (Phi q-Phi gamma)/((q-gamma)*Phi (q+beta)) := by sorry
