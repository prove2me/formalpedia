-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.killing_clock_product_path_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:45:57.260477+00:00
-- url     : https://prove2.me/submissions/fcf887d9-c574-4c5b-8d56-1ec4ba9b5724

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Theorems.hex_6a.hex_a1.Thm_AvramDividend_Classical_avram_ws01e_b_exp_clock_toNNReal_strict_tail
import Theorems.hex_6d.hex_8a.Thm_Kyprianou_Ch09_McKean_aeIndependentProductMap

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (x : ℝ) (q : Time) (hq : 0 < q)
    (e : Ω → Mass) (he : AEMeasurable e (X.law x))
    (hExp : Killing.HasExponentialKilling (X.law x) e q)
    (hI : IndependentKilling X e) :
    (X.law x).map (fun w => ((fun t : Time => X.path t w),e w)) =
       ((X.law x).prod (expMeasure (q : ℝ))).map
         (fun p : Ω × ℝ => ((fun t : Time => X.path t p.1),(Real.toNNReal p.2 : Mass))) := by
  let P := X.law x
  let L := expMeasure (q : ℝ)
  let Y : Ω → Time → ℝ := fun w t => X.path t w
  let E : ℝ → Mass := fun r => Real.toNNReal r
  letI : IsProbabilityMeasure P := X.probability x
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  letI : IsProbabilityMeasure L := isProbabilityMeasure_expMeasure hqr
  have hY : Measurable Y := measurable_pi_lambda _ X.coordinate_measurable
  have hE : Measurable E := ENNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable
  letI : IsProbabilityMeasure (P.map e) := Measure.isProbabilityMeasure_map he
  letI : IsProbabilityMeasure (L.map E) := Measure.isProbabilityMeasure_map hE.aemeasurable
  have hTail (b : Mass) : (P.map e) (Ioi b) = (L.map E) (Ioi b) := by
    by_cases h : b = ⊤
    · simp [h]
    · have hB : (b.toNNReal : Mass) = b := ENNReal.coe_toNNReal h
      rw [← hB,Measure.map_apply_of_aemeasurable he measurableSet_Ioi,Measure.map_apply hE measurableSet_Ioi]
      have hR : E ⁻¹' Ioi (b.toNNReal : Mass) = {r | b.toNNReal < Real.toNNReal r} := by
        ext r
        simp [E]
      rw [hR]
      change P {w | (b.toNNReal : Mass) < e w} = L {r | b.toNNReal < Real.toNNReal r}
      rw [hExp,AvramDividend.Classical.avram_ws01e_b_exp_clock_toNNReal_strict_tail _ hqr]
  have hLaw : P.map e = L.map E := by
    apply Measure.ext_of_Iic
    intro b
    rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,measure_univ,hTail]
  have hi : IndepFun e Y P := hI x
  rw [hi.symm.map_prod_eq_prod_map_map hY.aemeasurable he,hLaw]
  exact (Kyprianou.Ch09.McKean.aeIndependentProductMap P L Y E hY.aemeasurable hE.aemeasurable).symm
