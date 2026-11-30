-- Prove2me | solution 1 for Kyprianou.Ch05.positiveMeanLaplaceStrictV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:14:30.567183+00:00
-- url     : https://prove2.me/submissions/fb223dae-01f1-4185-9d4a-890a90ae7642

import Theorems.hex_bc.hex_59.Thm_Kyprianou_Ch05_subordinatorLaplacePositiveBound
import Theorems.hex_1a.hex_a0.Thm_Kyprianou_Ch05_subordinatorLaplaceOneForcesZero
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Positive mean implies strictly subunit Laplace transform -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (-Y 1 w)) ∂P) < 1 := by
  have hb := (subordinatorLaplacePositiveBound P Y hKilled.1 1 (by norm_num) 1).2
  simp only [neg_one_mul] at hb
  refine lt_of_le_of_ne hb ?_
  intro he
  have hz := subordinatorLaplaceOneForcesZero P Y hKilled.1 1 (by norm_num) 1
    (by simpa only [neg_one_mul] using he)
  have hzero : (∫ w, Y 1 w ∂P) = 0 := by
    rw [integral_congr_ae hz]
    simp
  linarith
