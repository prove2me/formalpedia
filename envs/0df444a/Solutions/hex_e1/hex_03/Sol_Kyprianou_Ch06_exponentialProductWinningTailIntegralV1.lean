-- Prove2me | solution 1 for Kyprianou.Ch06.exponentialProductWinningTailIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:49:03.047164+00:00
-- url     : https://prove2.me/submissions/212191ee-d86b-4688-9abc-4628be8f3bac

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Theorems.hex_84.hex_2c.Thm_Kyprianou_Ch01_exponentialRateSurvival

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false


/-- Product exponential law evaluated on the winning-clock region above a threshold. -/
theorem solution (a b t : Real) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    (expMeasure a).prod (expMeasure b) {p : Real × Real | t < p.1 ∧ p.1 < p.2} =
      ENNReal.ofReal (∫ x in Ioi t, a * Real.exp (-((a+b)*x))) := by
  let _ : IsProbabilityMeasure (expMeasure b) := isProbabilityMeasure_expMeasure hb
  let W : Set (Real × Real) := {p | t < p.1 ∧ p.1 < p.2}
  have hW : MeasurableSet W :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  change (expMeasure a).prod (expMeasure b) W = _
  rw [Measure.prod_apply hW]
  let g : Real → ENNReal := fun x => ENNReal.ofReal (Real.exp (-(b*x)))
  have hg : Measurable g := by fun_prop
  have he : (fun x => expMeasure b (Prod.mk x ⁻¹' W)) = (Ioi t).indicator g := by
    funext x
    by_cases hx : t < x
    · have hs : Prod.mk x ⁻¹' W = Ioi x := by ext y; simp [W, hx]
      rw [hs, Set.indicator_of_mem (show x ∈ Ioi t from hx)]
      have hs' := Kyprianou.Ch01.exponentialRateSurvival b x hb (ht.trans hx.le)
      change (expMeasure b (Ioi x)).toReal = _ at hs'
      rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure b) (Ioi x)), hs']
    · have hs : Prod.mk x ⁻¹' W = ∅ := by ext y; simp [W, hx]
      rw [hs, measure_empty, Set.indicator_of_notMem (show x ∉ Ioi t from hx)]
  rw [he]
  change ∫⁻ x, (Ioi t).indicator g x ∂(volume.withDensity (gammaPDF 1 a)) = _
  have hpdf : Measurable (gammaPDF 1 a) := by
    exact (measurable_gammaPDFReal 1 a).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hpdf (hg.indicator measurableSet_Ioi)]
  have hm : (fun x => gammaPDF 1 a x * (Ioi t).indicator g x) =
      (Ioi t).indicator (fun x => ENNReal.ofReal (a * Real.exp (-((a+b)*x)))) := by
    funext x
    by_cases hx : x ∈ Ioi t
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      change exponentialPDF a x * ENNReal.ofReal (Real.exp (-(b*x))) = _
      rw [exponentialPDF_of_nonneg (ht.trans (le_of_lt hx)),
        ← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.exp_pos _).le),
        mul_assoc, ← Real.exp_add]
      ring_nf
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  change (∫⁻ x, gammaPDF 1 a x * (Ioi t).indicator g x) = _
  rw [hm, lintegral_indicator measurableSet_Ioi]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · have hi := (integrableOn_exp_mul_Ioi (a := -(a+b)) (by linarith) t).const_mul a
    simpa only [neg_mul] using hi
  · exact Filter.Eventually.of_forall (fun _ => mul_nonneg ha.le (Real.exp_pos _).le)
