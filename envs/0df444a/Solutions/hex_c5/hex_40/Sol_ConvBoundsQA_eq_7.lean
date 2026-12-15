-- Prove2me | solution 1 for ConvBoundsQA.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:45:33.980859+00:00
-- url     : https://prove2.me/submissions/f005ce1b-9ee9-4199-8334-91b4c5da7cf9

import Mathlib
import Definitions.hex_c1.hex_85.Def_ConvBoundsQA_qPlus
import Definitions.hex_a1.hex_55.Def_ConvBoundsQA_R

open MeasureTheory Filter Topology

open ConvBoundsQA

lemma cb_qPlus_mono (μ : Measure ℝ) {t t' : ℝ} (h : t ≤ t') : qPlus t μ ≤ qPlus t' μ := by
  unfold qPlus
  apply sInf_le_sInf
  apply Set.image_mono
  intro x hx
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hx

lemma cb_g_meas (μ : Measure ℝ) : Measurable (fun u : ℝ => qPlus (1 - u) μ) := by
  have : Antitone (fun u : ℝ => qPlus (1 - u) μ) := fun a b hab => cb_qPlus_mono μ (by linarith)
  exact this.measurable

lemma cb_R_real (μ : Measure ℝ) (β α : ℝ) (h : ℝ → ℝ)
    (hint : IntegrableOn h (Set.Ioo β (β + α)))
    (hg : ∀ u ∈ Set.Ioo β (β + α), qPlus (1 - u) μ = ((h u : ℝ) : EReal)) :
    R β α μ = ((α⁻¹ * ∫ u in Set.Ioo β (β + α), h u : ℝ) : EReal) := by
  have hmax : ∀ a : ℝ, ENNReal.ofReal (max a 0) = ENNReal.ofReal a := by
    intro a
    rcases le_total a 0 with h | h
    · simp [h, ENNReal.ofReal_of_nonpos h]
    · simp [h]
  have hP : RPos β α μ = ENNReal.ofReal (∫ u in Set.Ioo β (β + α), max (h u) 0) := by
    unfold RPos
    rw [setLIntegral_congr Ioo_ae_eq_Icc.symm,
      ofReal_integral_eq_lintegral_ofReal (hint.pos_part) (ae_of_all _ fun u => le_max_right _ _)]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro u hu
    simp only
    rw [hg u hu, EReal.real_coe_toENNReal, hmax]
  have hN : RNeg β α μ = ENNReal.ofReal (∫ u in Set.Ioo β (β + α), max (-h u) 0) := by
    unfold RNeg
    rw [setLIntegral_congr Ioo_ae_eq_Icc.symm,
      ofReal_integral_eq_lintegral_ofReal (hint.neg_part) (ae_of_all _ fun u => le_max_right _ _)]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro u hu
    simp only
    rw [hg u hu, ← EReal.coe_neg, EReal.real_coe_toENNReal, hmax]
  have h0P : 0 ≤ ∫ u in Set.Ioo β (β + α), max (h u) 0 :=
    integral_nonneg fun u => le_max_right _ _
  have h0N : 0 ≤ ∫ u in Set.Ioo β (β + α), max (-h u) 0 :=
    integral_nonneg fun u => le_max_right _ _
  have hsub : (∫ u in Set.Ioo β (β + α), max (h u) 0) - (∫ u in Set.Ioo β (β + α), max (-h u) 0)
      = ∫ u in Set.Ioo β (β + α), h u := by
    rw [← integral_sub hint.pos_part hint.neg_part]
    congr 1
    funext u
    rcases le_total (h u) 0 with h' | h'
    · rw [max_eq_right h', max_eq_left (by linarith)]; ring
    · rw [max_eq_left h', max_eq_right (by linarith)]; ring
  unfold R
  rw [hP, hN, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left h0P, max_eq_left h0N,
    ← EReal.coe_sub, hsub, ← EReal.coe_mul]

lemma cb_R_bounds (μ : Measure ℝ) (β α : ℝ) (hα : 0 < α) (c d : ℝ)
    (hb : ∀ u ∈ Set.Ioo β (β + α), (c : EReal) ≤ qPlus (1 - u) μ ∧ qPlus (1 - u) μ ≤ (d : EReal)) :
    (c : EReal) ≤ R β α μ ∧ R β α μ ≤ (d : EReal) := by
  set h : ℝ → ℝ := fun u => (qPlus (1 - u) μ).toReal with hh
  have hmeas : Measurable h := (cb_g_meas μ).ereal_toReal
  have hg : ∀ u ∈ Set.Ioo β (β + α), qPlus (1 - u) μ = ((h u : ℝ) : EReal) := by
    intro u hu
    obtain ⟨h1, h2⟩ := hb u hu
    rw [hh]
    simp only
    rw [EReal.coe_toReal]
    · intro htop; rw [htop] at h2; exact absurd h2 (not_le.mpr (EReal.coe_lt_top d))
    · intro hbot; rw [hbot] at h1; exact absurd h1 (not_le.mpr (EReal.bot_lt_coe c))
  have hcd : ∀ u ∈ Set.Ioo β (β + α), c ≤ h u ∧ h u ≤ d := by
    intro u hu
    obtain ⟨h1, h2⟩ := hb u hu
    rw [hg u hu] at h1 h2
    exact ⟨EReal.coe_le_coe_iff.mp h1, EReal.coe_le_coe_iff.mp h2⟩
  have hfin : volume (Set.Ioo β (β + α)) ≠ ⊤ := by simp
  have hint : IntegrableOn h (Set.Ioo β (β + α)) := by
    apply Measure.integrableOn_of_bounded (M := max |c| |d|) hfin hmeas.aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Ioo]
    apply ae_of_all
    intro u hu
    obtain ⟨h1, h2⟩ := hcd u hu
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have := neg_abs_le c; have := le_max_left |c| |d|; linarith
    · have := le_abs_self d; have := le_max_right |c| |d|; linarith
  rw [cb_R_real μ β α h hint hg, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  have hvol : (volume.restrict (Set.Ioo β (β + α))).real Set.univ = α := by
    simp [Measure.real, hα.le]
  have hc : ∫ u in Set.Ioo β (β + α), c ≤ ∫ u in Set.Ioo β (β + α), h u :=
    setIntegral_mono_on (integrableOn_const hfin) hint measurableSet_Ioo fun u hu => (hcd u hu).1
  have hd : ∫ u in Set.Ioo β (β + α), h u ≤ ∫ u in Set.Ioo β (β + α), d :=
    setIntegral_mono_on hint (integrableOn_const hfin) measurableSet_Ioo fun u hu => (hcd u hu).2
  rw [integral_const, hvol, smul_eq_mul] at hc hd
  constructor
  · rw [le_inv_mul_iff₀ hα]; linarith
  · rw [inv_mul_le_iff₀ hα]; linarith

lemma cb_exists_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) :
    ∃ a : ℝ, μ (Set.Iic a) < ENNReal.ofReal v := by
  have h := ProbabilityTheory.tendsto_cdf_atBot μ
  have : ∀ᶠ x in atBot, ProbabilityTheory.cdf μ x < v := h.eventually (gt_mem_nhds hv)
  obtain ⟨x, hx⟩ := this.exists
  refine ⟨x, ?_⟩
  rw [← ProbabilityTheory.ofReal_cdf μ x]
  exact (ENNReal.ofReal_lt_ofReal_iff hv).mpr hx

lemma cb_exists_gt (μ : Measure ℝ) [IsProbabilityMeasure μ] {v : ℝ} (hv : v < 1) :
    ∃ b : ℝ, ENNReal.ofReal v < μ (Set.Iic b) := by
  have h := ProbabilityTheory.tendsto_cdf_atTop μ
  have h1 : ∀ᶠ x in atTop, v < ProbabilityTheory.cdf μ x := h.eventually (lt_mem_nhds hv)
  have h2 : ∀ᶠ x in atTop, 0 < ProbabilityTheory.cdf μ x := h.eventually (lt_mem_nhds one_pos)
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  refine ⟨x, ?_⟩
  rw [← ProbabilityTheory.ofReal_cdf μ x]
  exact (ENNReal.ofReal_lt_ofReal_iff hx2).mpr hx1

/-- lower bound for qPlus from a point with small cdf -/
lemma cb_le_qPlus (μ : Measure ℝ) {v : ℝ} {a : ℝ} (ha : μ (Set.Iic a) ≤ ENNReal.ofReal v) :
    (a : EReal) ≤ qPlus v μ := by
  unfold qPlus
  apply le_sInf
  rintro _ ⟨x, hx, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hc
  push Not at hc
  exact absurd (lt_of_lt_of_le hx ((measure_mono (Set.Iic_subset_Iic.mpr hc.le)).trans ha)) (lt_irrefl _)

lemma cb_qPlus_le (μ : Measure ℝ) {v : ℝ} {b : ℝ} (hb : ENNReal.ofReal v < μ (Set.Iic b)) :
    qPlus v μ ≤ (b : EReal) := by
  unfold qPlus
  exact sInf_le ⟨b, hb, rfl⟩

lemma cb_le_qMinus (μ : Measure ℝ) {v : ℝ} {a : ℝ} (ha : μ (Set.Iic a) < ENNReal.ofReal v) :
    (a : EReal) ≤ qMinus v μ := by
  unfold qMinus
  apply le_sInf
  rintro _ ⟨x, hx, rfl⟩
  rw [EReal.coe_le_coe_iff]
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (hx.trans (measure_mono (Set.Iic_subset_Iic.mpr hc.le))) ha) (lt_irrefl _)

lemma cb_qMinus_le_qPlus (μ : Measure ℝ) (v : ℝ) : qMinus v μ ≤ qPlus v μ := by
  unfold qMinus qPlus
  apply sInf_le_sInf
  apply Set.image_mono
  intro x hx
  exact (show ENNReal.ofReal v < μ (Set.Iic x) from hx).le

lemma cb_qPlus_le_qMinus (μ : Measure ℝ) {v w : ℝ} (hw : 0 < w) (hvw : v < w) :
    qPlus v μ ≤ qMinus w μ := by
  unfold qMinus qPlus
  apply sInf_le_sInf
  apply Set.image_mono
  intro x hx
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hw).mpr hvw) hx

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (β : ℝ) (hβ : β ∈ Set.Ioo 0 1) :
    Tendsto (fun α => R β α μ) (𝓝[>] 0) (𝓝 (qMinus (1 - β) μ)) ∧
      Tendsto (fun α => R (β - α) α μ) (𝓝[>] 0) (𝓝 (qPlus (1 - β) μ)) := by
  obtain ⟨hβ0, hβ1⟩ := hβ
  have h1β : 0 < 1 - β := by linarith
  have h1β' : 1 - β < 1 := by linarith
  obtain ⟨a₀, ha₀⟩ := cb_exists_lt μ h1β
  obtain ⟨b₀, hb₀⟩ := cb_exists_gt μ h1β'
  have hLlow : (a₀ : EReal) ≤ qMinus (1 - β) μ := cb_le_qMinus μ ha₀
  have hL'up : qPlus (1 - β) μ ≤ (b₀ : EReal) := cb_qPlus_le μ hb₀
  have hLL' := cb_qMinus_le_qPlus μ (1 - β)
  -- a real upper bound for g on a right-neighbourhood interval of β
  constructor
  · rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨c, hac, hcL⟩ := EReal.lt_iff_exists_real_btwn.mp ha
      -- F c < 1 - β
      have hFc : μ (Set.Iic c) < ENNReal.ofReal (1 - β) := by
        by_contra hc
        push Not at hc
        have : qMinus (1 - β) μ ≤ (c : EReal) := sInf_le ⟨c, hc, rfl⟩
        exact absurd hcL (not_lt.mpr this)
      have hr : (μ (Set.Iic c)).toReal < 1 - β := ENNReal.toReal_lt_of_lt_ofReal hFc
      have hα₀ : 0 < 1 - β - (μ (Set.Iic c)).toReal := by linarith
      filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα
      obtain ⟨hα0, hα1⟩ := hα
      have hbd : ∀ u ∈ Set.Ioo β (β + α), (c : EReal) ≤ qPlus (1 - u) μ ∧
          qPlus (1 - u) μ ≤ (b₀ : EReal) := by
        intro u ⟨hu1, hu2⟩
        constructor
        · apply cb_le_qPlus
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic c))]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · exact (cb_qPlus_mono μ (by linarith)).trans hL'up
      exact lt_of_lt_of_le hac (cb_R_bounds μ β α hα0 c b₀ hbd).1
    · intro b hb
      obtain ⟨d, hLd, hdb⟩ := EReal.lt_iff_exists_real_btwn.mp hb
      -- lower bound: some real c with F c < 1 - β - α for small α
      obtain ⟨c, hc⟩ := cb_exists_lt μ (show 0 < (1 - β) / 2 by linarith)
      have hα₀ : 0 < (1 - β) / 2 := by linarith
      filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα
      obtain ⟨hα0, hα1⟩ := hα
      have hbd : ∀ u ∈ Set.Ioo β (β + α), (c : EReal) ≤ qPlus (1 - u) μ ∧
          qPlus (1 - u) μ ≤ (d : EReal) := by
        intro u ⟨hu1, hu2⟩
        constructor
        · apply cb_le_qPlus
          exact hc.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
        · exact ((cb_qPlus_le_qMinus μ h1β (by linarith)).trans hLd.le)
      exact lt_of_le_of_lt (cb_R_bounds μ β α hα0 c d hbd).2 hdb
  · rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨c, hac, hcL⟩ := EReal.lt_iff_exists_real_btwn.mp ha
      obtain ⟨b₁, hb₁⟩ := cb_exists_gt μ (show 1 - β / 2 < 1 by linarith)
      have hα₀ : 0 < β / 2 := by linarith
      filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα
      obtain ⟨hα0, hα1⟩ := hα
      have hbd : ∀ u ∈ Set.Ioo (β - α) (β - α + α), (c : EReal) ≤ qPlus (1 - u) μ ∧
          qPlus (1 - u) μ ≤ (b₁ : EReal) := by
        intro u ⟨hu1, hu2⟩
        constructor
        · exact hcL.le.trans (cb_qPlus_mono μ (by linarith))
        · apply cb_qPlus_le
          exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hb₁
      exact lt_of_lt_of_le hac (cb_R_bounds μ (β - α) α hα0 c b₁ hbd).1
    · intro b hb
      obtain ⟨d, hLd, hdb⟩ := EReal.lt_iff_exists_real_btwn.mp hb
      have hFd : ENNReal.ofReal (1 - β) < μ (Set.Iic d) := by
        unfold qPlus at hLd
        obtain ⟨_, ⟨x, hx, rfl⟩, hxd⟩ := sInf_lt_iff.mp hLd
        rw [EReal.coe_lt_coe_iff] at hxd
        exact lt_of_lt_of_le hx (measure_mono (Set.Iic_subset_Iic.mpr hxd.le))
      have hr : 1 - β < (μ (Set.Iic d)).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal h1β.le (measure_ne_top _ _)).mp hFd
      have hα₀ : 0 < (μ (Set.Iic d)).toReal - (1 - β) := by linarith
      filter_upwards [Ioo_mem_nhdsGT hα₀] with α hα
      obtain ⟨hα0, hα1⟩ := hα
      have hbd : ∀ u ∈ Set.Ioo (β - α) (β - α + α), (a₀ : EReal) ≤ qPlus (1 - u) μ ∧
          qPlus (1 - u) μ ≤ (d : EReal) := by
        intro u ⟨hu1, hu2⟩
        constructor
        · exact (hLlow.trans hLL').trans (cb_qPlus_mono μ (by linarith))
        · apply cb_qPlus_le
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic d))]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      exact lt_of_le_of_lt (cb_R_bounds μ (β - α) α hα0 a₀ d hbd).2 hdb
