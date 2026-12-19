-- Prove2me | solution 1 for NetTraffic.PoissonFBM.eq_4_9
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:38:55.910401+00:00
-- url     : https://prove2.me/submissions/dffbf4a5-320f-4446-a456-9e57d128c3f3

import Mathlib
import Definitions.hex_29.hex_1f.Def_NetTraffic_PoissonFBM_Setting

open MeasureTheory ProbabilityTheory Filter Topology Set NetTraffic.PoissonStable NetTraffic.PoissonFBM
open scoped ENNReal

private lemma pareto_tail {α x : ℝ} (hα : 0 < α) (hx : 1 ≤ x) :
    x ^ α * Fbar (paretoMeasure 1 α) x = 1 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [Fbar, measureReal_def, paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  have he : (∫⁻ y in Ioi x, paretoPDF 1 α y) =
      ∫⁻ y in Ioi x, ENNReal.ofReal (α * y ^ (-(α + 1))) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    rw [paretoPDF_of_le (hx.trans (le_of_lt hy)), Real.one_rpow, mul_one]
  rw [he, ← integral_eq_lintegral_of_nonneg_ae]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx0,
      show -(α + 1) + 1 = -α by ring, Real.rpow_neg hx0.le]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have : 0 < y := hx0.trans hy
    change 0 ≤ α * y ^ (-(α + 1))
    positivity
  · fun_prop

private lemma constant_sv {L : ℝ → ℝ} {C : ℝ} (hc : 0 < C) (h : ∀ x ≥ 1, L x = C) :
    IsSlowlyVarying L := by
  constructor
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rwa [h x hx]
  intro c hpos
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / c)] with x hx hx'
  rw [h x hx, h (c * x) (by rw [mul_comm]; exact (div_le_iff₀ hpos).mp hx'), div_self hc.ne']

private noncomputable def mixed (F : Measure ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (F + Measure.dirac 0)

private lemma mixed_tail (F : Measure ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Fbar (mixed F) x = Fbar F x / 2 := by
  simp [mixed, Fbar, measureReal_def, Measure.smul_apply, Measure.add_apply,
    not_lt.mpr hx, ENNReal.toReal_mul, div_eq_mul_inv, mul_comm]

private lemma mixed_law (F : Measure ℝ) [IsProbabilityMeasure F] (T : ℝ) :
    j1Law (mixed F) T = j1Law F T := by
  have hz : ((volume : Measure ℝ).prod (Measure.dirac (0 : ℝ))) (R1 T) = 0 := by
    apply measure_mono_null (t := (univ : Set ℝ) ×ˢ Ioi 0)
    · exact fun _ h => ⟨mem_univ _, h.2.2.1⟩
    · rw [Measure.prod_prod]
      simp
  unfold j1Law mixed
  rw [Measure.prod_smul_right, Measure.prod_add, Measure.smul_apply, smul_eq_mul,
    Measure.add_apply, hz, add_zero, Measure.restrict_smul, Measure.restrict_add,
    Measure.restrict_eq_zero.mpr hz, add_zero, Measure.map_smul, smul_smul,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), inv_inv, mul_right_comm,
    ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]

theorem solution : ¬ (∀ (Fon : Measure ℝ) [IsProbabilityMeasure Fon] (α : ℝ)
    (hF : NetTraffic.PoissonStable.HeavyTail Fon α),
    Tendsto (fun T => variance id (NetTraffic.PoissonStable.j1Law Fon T) /
      (T ^ 2 * NetTraffic.PoissonStable.Fbar Fon T)) atTop (𝓝 (sigma1sq α))) := by
  intro claim
  let α : ℝ := 3 / 2
  let F := paretoMeasure 1 α
  have hα : 0 < α := by norm_num [α]
  have : IsProbabilityMeasure F := isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hF : HeavyTail F α := by
    refine ⟨?_, by norm_num [α], by norm_num [α], constant_sv zero_lt_one (fun _ hx => pareto_tail hα hx)⟩
    unfold F paretoMeasure
    rw [withDensity_apply _ measurableSet_Iio]
    exact lintegral_paretoPDF_of_le zero_le_one
  have : IsProbabilityMeasure (mixed F) := by
    constructor
    rw [mixed, Measure.smul_apply, smul_eq_mul, Measure.add_apply, measure_univ, measure_univ,
      one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  have hm : HeavyTail (mixed F) α := by
    refine ⟨?_, hF.one_lt, hF.lt_two, constant_sv (show (0 : ℝ) < 1 / 2 by norm_num) ?_⟩
    · simp [mixed, Measure.smul_apply, Measure.add_apply, hF.nonneg]
    · intro x hx
      rw [mixed_tail F (zero_le_one.trans hx), ← mul_div_assoc, pareto_tail hα hx]
  have hlim := (claim F α hF).const_mul 2
  have he : 2 * sigma1sq α = sigma1sq α := by
    refine tendsto_nhds_unique (hlim.congr' ?_) (claim (mixed F) α hm)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T ht
    rw [mixed_law, mixed_tail F ht]
    ring
  norm_num [sigma1sq, α] at he
