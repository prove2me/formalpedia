-- Prove2me | Theorems.hex_0f.hex_b4.Thm_killedHeightOvershootUnconditionalTransformAtPositiveExponentV1
-- name    : killedHeightOvershootUnconditionalTransformAtPositiveExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:05:57.232292+00:00
-- url     : https://prove2.me/theorems/0fb4c924-8e31-5e98-a283-4b3ddd82c3b0
-- title:
--   Killed height overshoot transform at a strictly positive exponent
-- statement:
--   The exact overshoot potential identity uses only positivity at the selected Laplace variable, not positive killing. This gives the same identity for unkilled subordinators when their selected exponent is positive.

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_35.hex_dc.Def_Kyprianou_Ch05_TailRatioClassL
import Theorems.hex_a3.hex_2a.Thm_Kyprianou_Ch05_passageExponentGeKillingV1
import Theorems.hex_2a.hex_9a.Thm_Kyprianou_Ch05_passageWeightedPotentialFromFactorV1
import Theorems.hex_4e.hex_fa.Thm_Kyprianou_Ch05_killedPassageFiniteNullMeasurableV1
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem killedHeightOvershootUnconditionalTransformAtPositiveExponentV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real)
    (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
         Real.exp (-(t : Real) * (Phi theta-eta)))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (beta x : ℝ) (hbeta : 0 ≤ beta) (hx : 0 ≤ x) (hp : 0 < Phi beta) :
    (∫ w in {w : Omega | PassageFinite Y death x w},
       Real.exp (-beta*passageOvershoot Y death x w) ∂P) =
      Phi beta * (∫ z in Ioi x, Real.exp (-beta*(z-x)) ∂(U 0))  := by sorry
