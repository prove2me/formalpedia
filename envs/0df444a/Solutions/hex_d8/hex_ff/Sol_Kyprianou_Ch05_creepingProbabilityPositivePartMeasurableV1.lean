-- Prove2me | solution 1 for Kyprianou.Ch05.creepingProbabilityPositivePartMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:13.394837+00:00
-- url     : https://prove2.me/submissions/e6d3a51c-a708-4a4d-8adf-d92252f17dfe

import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_14.hex_d6.Thm_Kyprianou_Ch05_killedPassageMarkedDiscountKernelV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Use the accepted joint measurable clock and universal right evaluation in the discounted stopped-value formula. Tonelli measurability gives the positive-part creeping probability. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta) :
    Measurable (fun x : ℝ => if 0 < x then creepingProbability P Y death x else 0) := by
  classical
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  letI : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW
  let F : ℝ × (NNReal → ℝ) → ENNReal := fun z =>
    if E (z.2,(T z).toNNReal) = z.1 ∧ T z ≠ ⊤ then
      ENNReal.ofReal (Real.exp (-eta*(T z).toReal)) else 0
  have hF : Measurable F := by
    apply Measurable.ite
    · exact (measurableSet_eq_fun (hEm.comp (measurable_snd.prodMk
        (ENNReal.measurable_toNNReal.comp hTm))) measurable_fst).inter
        (measurableSet_eq_fun hTm measurable_const).compl
    · fun_prop
    · exact measurable_const
  have hK : Measurable (fun x : ℝ => ∫⁻ f, F (x,f) ∂(P.map W)) :=
    Measurable.lintegral_prod_right hF
  have hEq : (fun x : ℝ => if 0 < x then creepingProbability P Y death x else 0) =
      (fun x : ℝ => if 0 < x then (∫⁻ f, F (x,f) ∂(P.map W)).toReal else 0) := by
    funext x
    by_cases hx : 0 < x
    · rw [if_pos hx,if_pos hx]
      have h := killedPassageMarkedDiscountKernelV1 P Y death eta hKilled
        T hTm hT E hEm hE x hx {x} (measurableSet_singleton x)
      simpa [creepingProbability,passageOvershoot,sub_eq_zero,F,W] using
        congrArg ENNReal.toReal h
    · simp [hx]
  rw [hEq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (ENNReal.measurable_toReal.comp hK) measurable_const

