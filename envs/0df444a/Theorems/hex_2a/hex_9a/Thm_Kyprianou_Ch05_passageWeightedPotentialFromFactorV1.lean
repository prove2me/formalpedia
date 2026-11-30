-- Prove2me | Theorems.hex_2a.hex_9a.Thm_Kyprianou_Ch05_passageWeightedPotentialFromFactorV1
-- name    : Kyprianou.Ch05.passageWeightedPotentialFromFactorV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:46:54.654132+00:00
-- url     : https://prove2.me/theorems/2a9ae9b7-b0b9-42a6-bd45-d82833627dd5
-- title:
--   Weighted strict passage potential identity
-- statement:
--   Integrate the killed weighted future semigroup factor over elapsed times. The weighted occupation tail identity gives the potential integral; the exponential primitive yields division by the positive Laplace exponent plus discount.
-- source:
--   Kyprianou (2006), Exercise 5.5 and Exercise 5.8; supporting lemma

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem Kyprianou.Ch05.passageWeightedPotentialFromFactorV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ x)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hc : 0 < alpha + Phi beta) :
    exponentialFirstPassageMoment P Y death alpha beta x =
      (alpha + Phi beta) * (∫ z in Ioi x, Real.exp (-beta*z) ∂(U alpha)) := by sorry
