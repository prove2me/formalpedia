-- Prove2me | Theorems.hex_1c.hex_0d.Thm_Kyprianou_Ch05_unkilledZeroExponentForcesAllZeroV1
-- name    : Kyprianou.Ch05.unkilledZeroExponentForcesAllZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:04:40.185667+00:00
-- url     : https://prove2.me/theorems/1c0d7f39-55c6-44e2-86f2-81acf9ffd65a
-- title:
--   Zero Laplace exponent at one positive argument forces a zero path and zero exponent everywhere
-- statement:
--   Zero Laplace exponent at one positive argument forces a zero path and zero exponent everywhere
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledZeroExponentForcesAllZeroV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (a : Real) (ha : 0 < a) (hz : Phi a = 0) :
    (∀ᵐ w ∂P, ∀ t : NNReal, Y t w = 0) ∧ ∀ b : Real, 0 ≤ b → Phi b = 0 := by sorry
