-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.shiftedNegativeOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:48:46.074948+00:00
-- url     : https://prove2.me/submissions/b6d81317-d47f-4e50-b4aa-1e7d20cde222

import Theorems.hex_a5.hex_54.Thm_Renaud2019_Parisian_Bridges_occupationDiscountDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section

open scoped Classical in
theorem solution (f : ℝ≥0 → ℝ) (hf : Measurable f) (s t : ℝ≥0) :
    (negativeOccupation (fun u (_ : Unit) => f u) (s+t) ()).toReal -
      (negativeOccupation (fun u (_ : Unit) => f u) s ()).toReal =
    (negativeOccupation (fun u (_ : Unit) => f (s+u)) t ()).toReal := by
  classical
  let g (v : ℝ) := if 0 < v ∧ f v.toNNReal < 0 then (1:ℝ) else 0
  let z (v : ℝ) := if 0 < v ∧ f (s+v.toNNReal) < 0 then (1:ℝ) else 0
  have hg : Measurable g := Measurable.ite
    (measurableSet_Ioi.inter ((hf.comp measurable_real_toNNReal) measurableSet_Iio))
    measurable_const measurable_const
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff]
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact
        (measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top⟩
    exact Integrable.of_mem_Icc (0:ℝ) 1 hg.aemeasurable (ae_of_all _ (fun u => by
      by_cases h : 0 < u ∧ f u.toNNReal < 0 <;> simp [g,h]))
  have hA := (Bridges.occupationDiscountDerivative (fun u (_ : Unit) => f u) () hf 0 0).1
  have hZ := (Bridges.occupationDiscountDerivative (fun u (_ : Unit) => f (s+u)) ()
    (hf.comp (measurable_const.add measurable_id)) 0 0).1
  have he (v : ℝ≥0) :
      (negativeOccupation (fun u (_ : Unit) => f u) v ()).toReal = ∫ u in (0:ℝ)..(v:ℝ),g u := by
    simpa only [Real.toNNReal_coe] using hA (v:ℝ)
  rw [he (s+t),he s,NNReal.coe_add,← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 s) (hi s (s+t)),add_sub_cancel_left]
  have hzt : (negativeOccupation (fun u (_ : Unit) => f (s+u)) t ()).toReal = ∫ u in (0:ℝ)..(t:ℝ),z u := by
    simpa only [Real.toNNReal_coe] using hZ (t:ℝ)
  rw [hzt]
  have hJ := intervalIntegral.integral_comp_add_left (f := g) (a := 0) (b := (t:ℝ)) (s:ℝ)
  rw [add_zero] at hJ
  rw [← hJ]
  rw [intervalIntegral.integral_of_le t.coe_nonneg,intervalIntegral.integral_of_le t.coe_nonneg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  have hs : (0:ℝ) ≤ s := s.coe_nonneg
  have hu' := hu.1
  simp only [g,z,Real.toNNReal_add hs hu'.le,Real.toNNReal_coe,hu',true_and,
    add_pos_of_nonneg_of_pos hs hu']
