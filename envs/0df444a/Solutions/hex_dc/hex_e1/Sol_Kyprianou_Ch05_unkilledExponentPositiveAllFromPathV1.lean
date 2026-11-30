-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledExponentPositiveAllFromPathV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:07:15.838551+00:00
-- url     : https://prove2.me/submissions/437f0d98-27cf-4b74-bb17-28d8efe6d458

import Theorems.hex_1c.hex_0d.Thm_Kyprianou_Ch05_unkilledZeroExponentForcesAllZeroV1
import Theorems.hex_55.hex_e4.Thm_Kyprianou_Ch05_killedLaplaceExponent_nonneg
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- A positive Laplace exponent at one forces positive exponent at every positive argument. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (d : Real) (Pi : Measure Real) (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (h1 : 0 < Phi 1) : ∀ a : Real, 0 < a → 0 < Phi a := by
  intro a ha
  by_contra! h
  have hz := le_antisymm h (killedLaplaceExponent_nonneg 0 d Pi Phi hTriplet a ha.le)
  have hh := (unkilledZeroExponentForcesAllZeroV1 P Y death Phi hKilled
    hLaplaceLaw a ha hz).2 1 zero_le_one
  linarith
