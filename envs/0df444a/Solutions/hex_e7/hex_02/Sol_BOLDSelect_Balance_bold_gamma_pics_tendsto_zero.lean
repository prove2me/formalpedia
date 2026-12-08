-- Prove2me | solution 1 for BOLDSelect.Balance.bold_gamma_pics_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:55:57.139177+00:00
-- url     : https://prove2.me/submissions/a6f921a1-2a72-4c35-826e-eeca449b17e9

import Theorems.hex_fa.hex_e3.Thm_BOLDSelect_Balance_pics_tendsto_zero_of_consistent
import Theorems.hex_95.hex_3a.Thm_BOLDSelect_Balance_bold_consistency_gamma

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

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    Tendsto (fun n => P {ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop (𝓝 0) := by
  have hcons := bold_consistency_gamma hM P Fam k hk hFam μ hμ hμpos W hW θ0 hθ0 X hX
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0, hFam, if_pos (hμpos x)]
        exact gam_integrable _ _ (hk x) (div_pos (hk x) (hμpos x))
      exact (integrable_map_measure aestronglyMeasurable_id
        (hW.meas x 0).aemeasurable).1 h1
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) (fun k => W x k)) := by
      intro i j hij
      have := hW.indep.indepFun (i := (x, i)) (j := (x, j)) (by simpa using hij)
      exact this
    have hident : ∀ i, IdentDistrib (W x i) (W x 0) P P := fun i =>
      { aemeasurable_fst := (hW.meas x i).aemeasurable
        aemeasurable_snd := (hW.meas x 0).aemeasurable
        map_eq := by rw [hW.law x i, hW.law x 0] }
    have hmean : P[W x 0] = μ x := by
      have : ∫ ω, W x 0 ω ∂P = ∫ t, t ∂(P.map (W x 0)) := by
        exact (integral_map (f := fun t : ℝ => t) (hW.meas x 0).aemeasurable
          aestronglyMeasurable_id).symm
      rw [this, hW.law x 0, hFam, if_pos (hμpos x), gam_mean _ _ (hk x) (div_pos (hk x) (hμpos x))]
      field_simp
      exact mul_div_cancel_left₀ _ (hk x).ne'
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  exact pics_tendsto_zero_of_consistent P W hW.meas X hXm θ0 μ xstar hxstar hcons hslln
