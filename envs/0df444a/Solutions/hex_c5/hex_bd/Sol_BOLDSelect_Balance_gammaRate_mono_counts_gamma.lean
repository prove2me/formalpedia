-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_mono_counts_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:52.98422+00:00
-- url     : https://prove2.me/submissions/47e2a7c2-9605-49fd-8081-82ad09621870

import Theorems.hex_7b.hex_0a.Thm_BOLDSelect_Balance_gammaRate_mono_counts
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma gam_pdf_meas (k r : ℝ) : Measurable (gammaPDF k r) :=
  (measurable_gammaPDFReal k r).ennreal_ofReal

lemma gam_pdf_mul (k r x : ℝ) (hk : 0 < k) (hr : 0 < r) :
    (gammaPDF k r x).toReal • x =
      indicator (Ioi 0) (fun x => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) x := by
  rw [smul_eq_mul]
  by_cases h : 0 < x
  · rw [gammaPDF_of_nonneg h.le, indicator_of_mem (show x ∈ Ioi (0:ℝ) from h),
      ENNReal.toReal_ofReal (by positivity), Real.rpow_sub_one h.ne']
    field_simp
  · rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from h)]
    by_cases h0 : x = 0
    · subst h0; simp
    · rw [gammaPDF_of_neg (lt_of_le_of_ne (not_lt.1 h) h0)]; simp

lemma gam_integrableOn (k r : ℝ) (hk : 0 < k) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := r) (by linarith)
    (by norm_num) hr
  have h2 := h.const_mul (r ^ k / Real.Gamma k)
  exact IntegrableOn.congr_fun h2 (fun x _ => by simp [Real.rpow_one]) measurableSet_Ioi

lemma gam_integrable (k r : ℝ) (hk : 0 < k) (hr : 0 < r) : Integrable id (gammaMeasure k r) := by
  unfold gammaMeasure
  rw [integrable_withDensity_iff_integrable_smul' (gam_pdf_meas k r)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have : (fun x => (gammaPDF k r x).toReal • id x) =
      indicator (Ioi 0) (fun x => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) := by
    funext x; exact gam_pdf_mul k r x hk hr
  rw [this, integrable_indicator_iff measurableSet_Ioi]
  exact gam_integrableOn k r hk hr

lemma gam_mean (k r : ℝ) (hk : 0 < k) (hr : 0 < r) : ∫ x, x ∂(gammaMeasure k r) = k / r := by
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (gam_pdf_meas k r)
    (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have : (fun x => (gammaPDF k r x).toReal • x) =
      indicator (Ioi 0) (fun x => r ^ k / Real.Gamma k * (x ^ k * Real.exp (-(r * x)))) := by
    funext x; exact gam_pdf_mul k r x hk hr
  rw [this, integral_indicator measurableSet_Ioi, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := k + 1) (r := r) (by linarith) hr
  have e : ∫ x in Ioi (0:ℝ), x ^ k * Real.exp (-(r * x)) =
      ∫ t in Ioi (0:ℝ), t ^ (k + 1 - 1) * Real.exp (-(r * t)) := by
    congr 1; funext t; norm_num
  rw [e, h, Real.Gamma_add_one hk.ne', Real.div_rpow zero_le_one hr.le, Real.one_rpow,
    Real.rpow_add_one hr.ne']
  have hΓ := (Real.Gamma_pos_of_pos hk).ne'
  have hrk := (Real.rpow_pos_of_pos hr k).ne'
  field_simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by
  have hdom : ∀ z (u t : ℝ), 0 < u → 0 < t → (u, t) ∈ effDom Fam z := by
    intro z u t hu ht
    unfold effDom
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    refine interior_maximal ?_ hopen ⟨hu, ht⟩
    intro p hp
    simp only [mem_ofPred_eq]
    rw [rateI_gamma Fam k hk hFam z p.1 p.2 hp.2, if_pos hp.1]
    exact EReal.coe_ne_top _
  have hF : ∀ z, 0 < θ z → Fam z (θ z) = gammaMeasure (k z) (k z / θ z) := fun z hz => by
    rw [hFam, if_pos hz]
  have hP : ∀ z, 0 < θ z → IsProbabilityMeasure (Fam z (θ z)) := fun z hz => by
    rw [hF z hz]; exact isProbabilityMeasure_gammaMeasure (hk z) (div_pos (hk z) hz)
  have hI : ∀ z, 0 < θ z → Integrable id (Fam z (θ z)) := fun z hz => by
    rw [hF z hz]; exact gam_integrable _ _ (hk z) (div_pos (hk z) hz)
  have hm : ∀ z, 0 < θ z → ∫ t, t ∂(Fam z (θ z)) = θ z := fun z hz => by
    rw [hF z hz, gam_mean _ _ (hk z) (div_pos (hk z) hz)]
    have := hk z; field_simp
  have hpos : ∀ u ∈ uIcc (θ x) (θ y), 0 < u := by
    intro u hu
    rcases le_total (θ x) (θ y) with h | h
    · rw [uIcc_of_le h] at hu; linarith [hu.1]
    · rw [uIcc_of_ge h] at hu; linarith [hu.1]
  exact gammaRate_mono_counts Fam N N' θ x y (hP x hθx) (hI x hθx) (hm x hθx) (hP y hθy)
    (hI y hθy) (hm y hθy) (fun u hu => hdom x u _ (hpos u hu) hθx)
    (fun u hu => hdom y u _ (hpos u hu) hθy) hNx hNy


