-- Prove2me | solution 1 for KLP2012.Bridges.refractionSpectralScoreCancellation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:13:53.119543+00:00
-- url     : https://prove2.me/submissions/36d02f81-55e0-427d-83dd-9212e40b9bd7

import Mathlib
import Theorems.hex_7f.hex_3e.Thm_KLP2012_Bridges_exponentialScoreAntitone
open MeasureTheory Set Filter
noncomputable section
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (hm : Measurable w) (b δ B H : ℝ)
    (hb : 0≤b) (hδ : 0≤δ) (hH : 0<H)
    (hw : IntegrableOn w (Ioo (0:ℝ) b)) (hW : ∀ y ∈ Ioo (0:ℝ) b, H≤w y) :
    let J (t : ℝ) := ∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*w y
    let G (t : ℝ) := δ*Real.exp (b*t)+(B/H)*t-(δ/H)*(t*J t)
    let g (t : ℝ) := δ/t+B/H-(δ/H)*(∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*(w y-H))
    AntitoneOn g (Ioi 0) ∧ ∀ t>0,G t=t*g t := by
  intro J G g
  have hw0 : IntegrableOn (fun y=>w y-H) (Ioo (0:ℝ) b) :=
    hw.sub (integrableOn_const (measure_Ioo_lt_top.ne))
  refine ⟨KLP2012.Bridges.exponentialScoreAntitone (fun y=>w y-H) b δ (B/H) (δ/H) hw0
    (fun y hy=>sub_nonneg.mpr (hW y hy)) hδ (div_nonneg hδ hH.le),?_⟩
  intro t ht
  have heM : Measurable (fun y=>Real.exp (y*t)) := by fun_prop
  have hi : IntegrableOn (fun y=>Real.exp (y*t)*w y) (Ioo (0:ℝ) b) := by
    apply hw.bdd_mul (c:=Real.exp (b*t)) heM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=(volume : Measure ℝ))] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy.2.le ht.le)
  have heC : IntervalIntegrable (fun y=>Real.exp (y*t)) volume 0 b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hEC : (∫ y in Ioo (0:ℝ) b,Real.exp (y*t))=(Real.exp (b*t)-1)/t := by
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hb]
    have hd (y : ℝ) : HasDerivAt (fun z=>Real.exp (z*t)/t) (Real.exp (y*t)) y := by
      have h := (((hasDerivAt_id y).mul_const t).exp).div_const t
      simpa only [id_eq,one_mul,mul_div_cancel_right₀ _ ht.ne'] using h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>hd y) heC]
    simp [sub_div]
  have hsplit : (∫ y in Ioo (0:ℝ) b,Real.exp (y*t)*(w y-H)) = J t-H*((Real.exp (b*t)-1)/t) := by
    simp_rw [mul_sub,mul_comm _ H]
    rw [integral_sub hi ((heC.1.mono_set Ioo_subset_Ioc_self).const_mul H),integral_const_mul,hEC]
  dsimp only [G,g]
  rw [hsplit]
  field_simp [hH.ne',ht.ne']
  ring
