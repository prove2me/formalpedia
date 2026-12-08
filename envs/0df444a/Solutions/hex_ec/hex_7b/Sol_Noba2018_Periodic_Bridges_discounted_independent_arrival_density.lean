-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discounted_independent_arrival_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:20:53.652896+00:00
-- url     : https://prove2.me/submissions/8cf76a68-d40b-47a7-b84c-52d7c2674f66

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ≥0 × Ω → ℝ≥0∞) (hF : Measurable F) (q r : ℝ) (hr : 0 < r) :
    (∫⁻ z : Ω × ℝ, ENNReal.ofReal (Real.exp (-q*z.2)) * F (z.2.toNNReal,z.1)
      ∂(P.prod (expMeasure r))) =
      ENNReal.ofReal r * (∫⁻ t : ℝ≥0,
        ENNReal.ofReal (Real.exp (-(q+r)*(t : ℝ))) * ∫⁻ w, F (t,w) ∂P
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0:ℝ))))) := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let G (t : ℝ≥0) : ℝ≥0∞ := ∫⁻ w, F (t,w) ∂P
  have hG : Measurable G := hF.lintegral_prod_right'
  have hm : Measurable (fun z : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (-q*z.2)) * F (z.2.toNNReal,z.1)) := by
    exact (((measurable_const.mul measurable_snd).exp).ennreal_ofReal).mul
      (hF.comp ((measurable_snd.real_toNNReal).prodMk measurable_fst))
  have hS (t : ℝ) : ∫⁻ w, ENNReal.ofReal (Real.exp (-q*t))*F (t.toNNReal,w) ∂P =
      ENNReal.ofReal (Real.exp (-q*t))*G t.toNNReal :=
    lintegral_const_mul _ (hF.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_prod_symm' _ hm]
  simp_rw [hS]
  have hpdf : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  have hMea : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-q*t))*G t.toNNReal) :=
    (((measurable_const.mul measurable_id).exp).ennreal_ofReal).mul
      (hG.comp measurable_real_toNNReal)
  have he : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
  rw [he,lintegral_withDensity_eq_lintegral_mul _ hpdf hMea]
  let H (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-(q+r)*(t : ℝ))) * G t
  have hH : Measurable H :=
    (((measurable_const.mul (measurable_subtype_coe : Measurable (fun t : ℝ≥0 => (t : ℝ)))).exp).ennreal_ofReal).mul hG
  rw [lintegral_map hH measurable_real_toNNReal]
  have hMul : ENNReal.ofReal r * (∫⁻ t in Ici (0:ℝ), H t.toNNReal ∂volume) =
      ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal r * H t.toNNReal ∂volume :=
    (lintegral_const_mul _ (hH.comp measurable_real_toNNReal)).symm
  rw [hMul,← lintegral_indicator measurableSet_Ici]
  change (∫⁻ t, exponentialPDF r t * (ENNReal.ofReal (Real.exp (-q*t))*G t.toNNReal)) =
    ∫⁻ t, (Ici (0:ℝ)).indicator (fun u => ENNReal.ofReal r * H u.toNNReal) t
  congr 1
  funext t
  by_cases ht : 0 ≤ t
  · simp only [exponentialPDF_of_nonneg ht,Set.indicator,Set.mem_Ici,if_pos ht,H,
      Real.coe_toNNReal _ ht]
    have hExp : Real.exp (-(r*t))*Real.exp (-q*t) = Real.exp (-(q+r)*t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [ENNReal.ofReal_mul hr.le]
    calc
      _ = ENNReal.ofReal r * ((ENNReal.ofReal (Real.exp (-(r*t))) *
            ENNReal.ofReal (Real.exp (-q*t))) * G t.toNNReal) := by ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),hExp] <;> ac_rfl
  · simp [ht,exponentialPDF_of_neg (lt_of_not_ge ht)]
