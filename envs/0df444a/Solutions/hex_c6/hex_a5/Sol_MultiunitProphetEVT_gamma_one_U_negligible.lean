-- Prove2me | solution 1 for MultiunitProphetEVT.gamma_one_U_negligible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:02.202483+00:00
-- url     : https://prove2.me/submissions/b175a7ca-4a5e-4991-8057-3668e91e5a60

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Theorems.hex_d6.hex_30.Thm_MultiunitProphetEVT_frechet_tail_regVar
import Theorems.hex_50.hex_d7.Thm_MultiunitProphetEVT_U_tendsto_atTop_of_pos
import Theorems.hex_79.hex_33.Thm_MultiunitProphetEVT_gamma_one_tail_ratio

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (v : ℝ) : ResAllocGaps.quantile μ p ≤ v ↔ p ≤ cdf μ v := by
  set S := {w : ℝ | p ≤ cdf μ w} with hS
  have hbdd : BddBelow S := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists
    refine ⟨w, fun s hs => ?_⟩
    by_contra h
    push Not at h
    have := (cdf μ).mono h.le
    simp only [hS, mem_ofPred_eq] at hs
    linarith
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨w, hw.le⟩
  have hq : ResAllocGaps.quantile μ p = sInf S := rfl
  constructor
  · intro hqv
    have hup : ∀ w, v < w → p ≤ cdf μ w := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt (hq ▸ hqv) hw)
      exact le_trans hs ((cdf μ).mono hsw.le)
    have hrc : Tendsto (cdf μ) (nhdsWithin v (Ioi v)) (nhds (cdf μ v)) :=
      ((cdf μ).right_continuous v).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hrc (eventually_nhdsWithin_of_forall fun w hw => hup w hw)
  · intro h
    rw [hq]
    exact csInf_le hbdd h

/-- Below the quantile `U(t)`, the tail exceeds `1/t`. -/
private lemma tail_gt_of_lt_U (μ : Measure ℝ) [IsProbabilityMeasure μ] {t v : ℝ} (ht : 1 < t)
    (hv : v < U μ t) : 1 / t < tailF μ v := by
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact ht
  have hp1 : 1 - 1 / t < 1 := by have : 0 < 1 / t := by positivity
                                 linarith
  have h := (quantile_le_iff μ hp0 hp1 v).not.mp (not_le.mpr hv)
  unfold tailF
  push Not at h
  linarith


/-- At the quantile, `F̄(U(t)) ≤ 1/t`. -/
private lemma tail_U_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 1 < t) :
    tailF μ (U μ t) ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact ht
  have hp1 : 1 - 1 / t < 1 := by have : 0 < 1 / t := by positivity
                                 linarith
  have h := (quantile_le_iff μ hp0 hp1 (U μ t)).mp le_rfl
  unfold tailF
  linarith

/-- `n F̄(U(n)) → 1` in the Fréchet domain. -/
private lemma n_tail_U (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * tailF μ (U μ n)) atTop (nhds 1) := by
  obtain ⟨hpos, hrv⟩ := frechet_tail_regVar μ γ hγ hD
  have hU := U_tendsto_atTop_of_pos μ γ hγ hD
  rw [tendsto_order]
  constructor
  · intro l hl
    by_cases hl0 : l ≤ 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      have := hpos (U μ n)
      have : 0 < (n : ℝ) * tailF μ (U μ n) := by positivity
      linarith
    push Not at hl0
    have hc : Tendsto (fun d : ℝ => d ^ (-1 / γ)) (nhds 1) (nhds 1) := by
      have := (Real.continuousAt_rpow_const 1 (-1 / γ) (Or.inl one_ne_zero)).tendsto
      rwa [Real.one_rpow] at this
    have hev : ∀ᶠ d in nhdsWithin (1 : ℝ) (Ioi 1), l < d ^ (-1 / γ) :=
      nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds hl))
    obtain ⟨d, hdl, hd1⟩ := (hev.and self_mem_nhdsWithin).exists
    have hd1' : (1 : ℝ) < d := hd1
    have hd0 : 0 < d := lt_trans one_pos hd1'
    have hx : Tendsto (fun n : ℕ => d⁻¹ * U μ n) atTop atTop :=
      hU.const_mul_atTop (inv_pos.mpr hd0)
    have hr := (hrv d hd0).comp hx
    filter_upwards [hr.eventually (lt_mem_nhds hdl), hU.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 1] with n h1 h2 h3
    simp only [Function.comp_apply] at h1
    rw [show d * (d⁻¹ * U μ n) = U μ n by field_simp] at h1
    have hlt : d⁻¹ * U μ n < U μ n := by
      have : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd1'
      nlinarith
    have hn1 : (1 : ℝ) < n := by exact_mod_cast h3
    have hn0 : (0 : ℝ) < n := by linarith
    have htail := tail_gt_of_lt_U μ hn1 hlt
    have hpd := hpos (d⁻¹ * U μ n)
    rw [lt_div_iff₀ hpd] at h1
    rw [div_lt_iff₀ hn0] at htail
    calc l = l * 1 := (mul_one l).symm
      _ < l * (tailF μ (d⁻¹ * U μ n) * n) := mul_lt_mul_of_pos_left htail hl0
      _ = (l * tailF μ (d⁻¹ * U μ n)) * n := by ring
      _ < tailF μ (U μ n) * n := mul_lt_mul_of_pos_right h1 hn0
      _ = n * tailF μ (U μ n) := mul_comm _ _
  · intro u hu
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have := tail_U_le μ hn'
    have hn0 : (0 : ℝ) < n := by linarith
    calc (n : ℝ) * tailF μ (U μ n) ≤ n * (1 / n) := mul_le_mul_of_nonneg_left this hn0.le
      _ = 1 := by field_simp
      _ < u := hu


/-- In `D_1` with finite mean, `U(n) = o(n ∫_{U(n)}^∞ F̄)`. -/
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : Integrable (fun x : ℝ => x) μ) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 1)) :
    Tendsto (fun n : ℕ => U μ n / (n * ∫ u in Ioi (U μ n), tailF μ u)) atTop (nhds 0) := by
  obtain ⟨hpos, -⟩ := frechet_tail_regVar μ 1 one_pos hD
  have hU := U_tendsto_atTop_of_pos μ 1 one_pos hD
  obtain ⟨hRpos, hratio⟩ := gamma_one_tail_ratio μ hmean hD
  have h1 := hratio.comp hU
  have h2 := n_tail_U μ 1 one_pos hD
  have h3 := h1.div h2 one_ne_zero
  rw [zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [hU.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hUn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := hRpos _ hUn
  have := hpos (U μ n)
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp

