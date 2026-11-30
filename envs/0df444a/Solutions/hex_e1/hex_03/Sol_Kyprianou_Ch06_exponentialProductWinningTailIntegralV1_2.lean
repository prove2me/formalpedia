-- Prove2me | solution 2 for Kyprianou.Ch06.exponentialProductWinningTailIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:50:40.913139+00:00
-- url     : https://prove2.me/submissions/c4bfd0f0-37ae-4e74-9c5b-ba62a16ea204

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Theorems.hex_84.hex_2c.Thm_Kyprianou_Ch01_exponentialRateSurvival
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (a b t : Real) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    (expMeasure a).prod (expMeasure b) {p : Real × Real | t < p.1 ∧ p.1 < p.2} =
      ENNReal.ofReal (∫ x in Ioi t, a * Real.exp (-((a+b)*x))) := by
  let := isProbabilityMeasure_expMeasure ha
  let := isProbabilityMeasure_expMeasure hb
  have hm : MeasurableSet {p : Real × Real | t < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  rw [Measure.prod_apply hm]
  have he (x : Real) (hx : t < x) :
      expMeasure b (Ioi x) = ENNReal.ofReal (Real.exp (-(b*x))) := by
    rw [← Kyprianou.Ch01.exponentialRateSurvival b x hb (ht.trans hx.le)]
    exact (ENNReal.ofReal_toReal (measure_ne_top (expMeasure b) (Ioi x))).symm
  have hsection : ∀ x : Real, expMeasure b
      (Prod.mk x ⁻¹' {p : Real × Real | t < p.1 ∧ p.1 < p.2}) =
      (Ioi t).indicator (fun x => ENNReal.ofReal (Real.exp (-(b*x)))) x := by
    intro x
    by_cases hx : t < x
    · rw [Set.indicator_of_mem (show x ∈ Ioi t from hx)]
      have hh : Prod.mk x ⁻¹' {p : Real × Real | t < p.1 ∧ p.1 < p.2} = Ioi x := by
        ext y; simp [hx]
      rw [hh, he x hx]
    · rw [Set.indicator_of_notMem (show x ∉ Ioi t from hx)]
      have hh : Prod.mk x ⁻¹' {p : Real × Real | t < p.1 ∧ p.1 < p.2} = ∅ := by
        ext y; simp [hx]
      simp [hh]
  rw [lintegral_congr hsection]
  have hd : Measurable (gammaPDF 1 a) := by
    unfold gammaPDF gammaPDFReal
    apply Measurable.ennreal_ofReal
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hg : Measurable (fun x : Real => ENNReal.ofReal (Real.exp (-(b*x)))) := by
    fun_prop
  change (∫⁻ x, (Ioi t).indicator _ x ∂volume.withDensity (gammaPDF 1 a)) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume hd (hg.indicator measurableSet_Ioi)]
  have hmul : ∀ x : Real, gammaPDF 1 a x *
      (Ioi t).indicator (fun x => ENNReal.ofReal (Real.exp (-(b*x)))) x =
      (Ioi t).indicator (fun x => ENNReal.ofReal (a * Real.exp (-((a+b)*x)))) x := by
    intro x
    by_cases hx : t < x
    · rw [Set.indicator_of_mem (show x ∈ Ioi t from hx), Set.indicator_of_mem (show x ∈ Ioi t from hx)]
      change exponentialPDF a x * _ = _
      rw [exponentialPDF_of_nonneg (ht.trans hx.le), ← ENNReal.ofReal_mul
        (mul_nonneg ha.le (Real.exp_pos _).le)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2 <;> ring
    · simp [Set.indicator_of_notMem (show x ∉ Ioi t from hx)]
  change (∫⁻ x, gammaPDF 1 a x * (Ioi t).indicator
    (fun x => ENNReal.ofReal (Real.exp (-(b*x)))) x) = _
  rw [lintegral_congr hmul, lintegral_indicator measurableSet_Ioi]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · have h := integrableOn_exp_mul_Ioi (a := -(a+b)) (by linarith) t
    simpa only [neg_mul] using h.const_mul a
  · exact Filter.Eventually.of_forall fun x => mul_nonneg ha.le (Real.exp_pos _).le
