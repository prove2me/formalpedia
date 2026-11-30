-- Prove2me | solution 1 for JLPotAB.ab_loss_fresh
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:39.521895+00:00
-- url     : https://prove2.me/submissions/b0ca8fe6-ad6a-4e12-b9b4-e3331797f438

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB
import Theorems.hex_96.hex_b5.Thm_JLPotAB_ab_density

open MeasureTheory Set

namespace AFAux
open JLPot JLPotAB

variable {n : ℕ}

theorem bidCDF_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) : Monotone (bidCDF μ w) := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun p (hp : p.2 ≤ a) => show p.2 ≤ b from le_trans hp hab))

theorem rate_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) (b : ℝ) : 0 ≤ rate μ w b :=
  div_nonneg ((bidCDF_mono μ w).deriv_nonneg) ENNReal.toReal_nonneg

theorem rate_meas (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) : Measurable (rate μ w) :=
  (measurable_deriv _).div (bidCDF_mono μ w).measurable

theorem srate_meas (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    Measurable (srate μ) := by
  unfold srate
  exact Finset.measurable_sum _ (fun w _ => rate_meas μ w)

theorem ell_meas (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    Measurable (ell μ) :=
  measurable_id.add (measurable_const.div (srate_meas μ))

theorem maxBid_meas : Measurable (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => fun x : Fin (n + 1) → ℝ × ℝ => (x j).2) := by
    funext x; simp [maxBid, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun j _ => (measurable_pi_apply j).snd)

theorem maxVal_meas : Measurable (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => fun x : Fin (n + 1) → ℝ × ℝ => (x j).1) := by
    funext x; simp [maxVal, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun j _ => (measurable_pi_apply j).fst)

theorem hasDerivAt_prod_rate (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (s : Finset (Fin (n + 1)))
    (b : ℝ) (hd : ∀ k ∈ s, DifferentiableAt ℝ (bidCDF μ k) b)
    (hpos : ∀ k ∈ s, bidCDF μ k b ≠ 0) :
    HasDerivAt (fun t => ∏ k ∈ s, bidCDF μ k t)
      ((∏ k ∈ s, bidCDF μ k b) * ∑ k ∈ s, rate μ k b) b := by
  classical
  have := HasDerivAt.fun_finsetProd (u := s) (f := fun k t => bidCDF μ k t)
    (f' := fun k => deriv (bidCDF μ k) b) (fun k hk => (hd k hk).hasDerivAt)
  have e : (∑ i ∈ s, (∏ j ∈ s.erase i, bidCDF μ j b) • deriv (bidCDF μ i) b) =
      (∏ k ∈ s, bidCDF μ k b) * ∑ k ∈ s, rate μ k b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [smul_eq_mul, rate, ← Finset.mul_prod_erase s _ hi]
    have := hpos i hi
    field_simp
  rw [e] at this
  exact this

theorem bidCDF_pos_of_top (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (b : ℝ) (hb : 0 < topCDF μ b)
    (k : Fin (n + 1)) : 0 < bidCDF μ k b := by
  rcases (ENNReal.toReal_nonneg : (0:ℝ) ≤ bidCDF μ k b).lt_or_eq with h | h
  · exact h
  · exfalso
    have : topCDF μ b = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h.symm
    linarith

theorem compCDF_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (w : Fin (n + 1)) (t : ℝ) :
    0 ≤ compCDF μ w t := Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)

theorem top_eq_mul (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (w : Fin (n + 1)) (t : ℝ) :
    topCDF μ t = bidCDF μ w t * compCDF μ w t :=
  (Finset.mul_prod_erase Finset.univ (fun k => bidCDF μ k t) (Finset.mem_univ w)).symm

theorem ab_winner (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (w : Fin (n + 1)) :
    ∀ᵐ p ∂(μ w), g < p.2 → ∀ D, HasDerivAt (topCDF μ) D p.2 →
      topCDF μ p.2 ≤ (p.1 - p.2) * D := by
  have := h.prob
  filter_upwards [h.win w, h.val w] with p hwin hval hgb D hD
  set b := p.2 with hb
  set v := p.1 with hv
  have hvb : 0 ≤ v - b := by linarith [hval.2.2]
  -- key inequality for c ∈ (g, b)
  have key : ∀ c ∈ Ioo g b, topCDF μ c ≤ (v - b) * slope (topCDF μ) b c := by
    intro c hc
    have hw := hwin hgb c hc.1 hc.2.le
    have hBc := bidCDF_mono μ w hc.2.le
    have hB0 : 0 ≤ bidCDF μ w c := ENNReal.toReal_nonneg
    have hGb := compCDF_nonneg μ w b
    have hGc := compCDF_nonneg μ w c
    have hcb : 0 < b - c := by linarith [hc.2]
    rw [slope_def_field, top_eq_mul μ w b, top_eq_mul μ w c]
    have h1 : (b - c) * (bidCDF μ w c * compCDF μ w c) ≤
        (v - b) * (bidCDF μ w b * compCDF μ w b - bidCDF μ w c * compCDF μ w c) := by
      have h2 : (b - c) * compCDF μ w c ≤ (v - b) * (compCDF μ w b - compCDF μ w c) := by
        nlinarith
      have h3 : bidCDF μ w c * compCDF μ w b ≤ bidCDF μ w b * compCDF μ w b :=
        mul_le_mul_of_nonneg_right hBc hGb
      nlinarith [mul_le_mul_of_nonneg_left h2 hB0, mul_nonneg hvb (sub_nonneg.2 h3)]
    rw [show (v - b) * ((bidCDF μ w c * compCDF μ w c - bidCDF μ w b * compCDF μ w b) / (c - b)) =
      ((v - b) * (bidCDF μ w b * compCDF μ w b - bidCDF μ w c * compCDF μ w c)) / (b - c) by
        field_simp [hcb.ne', (show c - b ≠ 0 by linarith)]; ring]
    rw [le_div_iff₀ hcb]; linarith
  have hlim1 : Filter.Tendsto (slope (topCDF μ) b) (nhdsWithin b (Iio b)) (nhds D) :=
    (hasDerivAt_iff_tendsto_slope.1 hD).mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
  have hlim2 : Filter.Tendsto (topCDF μ) (nhdsWithin b (Iio b)) (nhds (topCDF μ b)) :=
    hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (hlim1.const_mul (v - b)).sub hlim2
  have : 0 ≤ (v - b) * D - topCDF μ b := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hgb] with c hc
    linarith [key c hc]
  linarith

theorem pi_update {N : ℕ} {X : Type*} [MeasurableSpace X] (μ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (w : Fin N) (f : (Fin N → X) → ENNReal)
    (hf : Measurable f) :
    ∫⁻ y, f y ∂(Measure.pi μ) = ∫⁻ q, ∫⁻ y, f (Function.update y w q) ∂(Measure.pi μ) ∂(μ w) := by
  have hupd : Measurable (fun p : (Fin N → X) × X => Function.update p.1 w p.2) :=
    measurable_update'
  have hg : Measurable (fun y => ∫⁻ q, f (Function.update y w q) ∂(μ w)) :=
    (hf.comp hupd).lintegral_prod_right'
  have key : ∫⁻ y, f y ∂(Measure.pi μ) =
      ∫⁻ y, (∫⁻ q, f (Function.update y w q) ∂(μ w)) ∂(Measure.pi μ) := by
    refine lintegral_eq_of_lmarginal_eq {w} hf hg ?_
    funext x
    rw [lmarginal_singleton, lmarginal_singleton]
    simp only [Function.update_idem]
    rw [lintegral_const, measure_univ, mul_one]
  rw [key, lintegral_lintegral_swap]
  exact (hf.comp hupd).aemeasurable

theorem af_point (y : Fin (n + 1) → ℝ × ℝ) (w : Fin (n + 1)) (p q : ℝ × ℝ) (b ℓ : ℝ)
    (hl : ℓ ≤ p.1) (hq1 : q.1 ≤ p.1) (hq2 : q.2 ≤ b) :
    (if maxBid (Function.update y w p) ≤ b then
        ENNReal.ofReal (maxVal (Function.update y w p) - p.1) else 0) ≤
    (if maxBid (Function.update y w q) ≤ b then
        ENNReal.ofReal (max (maxVal (Function.update y w q)) ℓ -
          max ℓ (Function.update y w q w).1) else 0) := by
  classical
  by_cases hp : maxBid (Function.update y w p) ≤ b
  · have hq : maxBid (Function.update y w q) ≤ b := by
      refine Finset.sup'_le _ _ (fun k _ => ?_)
      by_cases hk : k = w
      · subst hk; simpa using hq2
      · have := Finset.le_sup' (fun j => (Function.update y w p j).2) (Finset.mem_univ k)
        simp only [Function.update_of_ne hk] at this ⊢
        exact le_trans this hp
    rw [if_pos hp, if_pos hq]
    apply ENNReal.ofReal_le_ofReal
    simp only [Function.update_self]
    set Mq := maxVal (Function.update y w q)
    have h1 : maxVal (Function.update y w p) ≤ max Mq p.1 := by
      refine Finset.sup'_le _ _ (fun k _ => ?_)
      by_cases hk : k = w
      · subst hk; simp
      · have := Finset.le_sup' (fun j => (Function.update y w q j).1) (Finset.mem_univ k)
        simp only [Function.update_of_ne hk] at this ⊢
        exact le_trans this (le_max_left _ _)
    have h2 : q.1 ≤ Mq := by
      have := Finset.le_sup' (fun j => (Function.update y w q j).1) (Finset.mem_univ w)
      simp only [Function.update_self] at this
      exact this
    have ha : max ℓ q.1 ≤ max Mq ℓ := max_le (le_max_right _ _) (h2.trans (le_max_left _ _))
    have ha2 : max ℓ q.1 ≤ p.1 := max_le hl hq1
    rcases le_total Mq p.1 with hc | hc
    · rw [max_eq_right hc] at h1; linarith
    · rw [max_eq_left hc] at h1; linarith [le_max_left Mq ℓ]
  · rw [if_neg hp]; exact zero_le

end AFAux

open JLPot JLPotAB AFAux in
theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (w : Fin (n + 1)) :
    ∫⁻ p, (if g < p.2 then ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
        ENNReal.ofReal (maxVal (Function.update y w p) - p.1) else 0) ∂(Measure.pi μ)
        else 0) ∂(μ w) ≤
    ∫⁻ b in Ioi g, ENNReal.ofReal (rate μ w b) *
      ∫⁻ y, (if maxBid y ≤ b then
        ENNReal.ofReal (max (maxVal y) (ell μ b) - max (ell μ b) (y w).1) else 0)
        ∂(Measure.pi μ) := by
  classical
  have := h.prob
  have hGm : Measurable (fun z : (Fin (n + 1) → ℝ × ℝ) × ℝ =>
      if maxBid z.1 ≤ z.2 then
        ENNReal.ofReal (max (maxVal z.1) (ell μ z.2) - max (ell μ z.2) (z.1 w).1) else 0) :=
    Measurable.ite (measurableSet_le (maxBid_meas.comp measurable_fst) measurable_snd)
      (ENNReal.measurable_ofReal.comp
        (((maxVal_meas.comp measurable_fst).max ((ell_meas μ).comp measurable_snd)).sub
          (((ell_meas μ).comp measurable_snd).max
            ((measurable_pi_apply w).comp measurable_fst).fst)))
      measurable_const
  set Rf : ℝ → ENNReal := fun b => ∫⁻ y, (if maxBid y ≤ b then
        ENNReal.ofReal (max (maxVal y) (ell μ b) - max (ell μ b) (y w).1) else 0)
        ∂(Measure.pi μ) with hRf
  have hRm : Measurable Rf := hGm.lintegral_prod_left'
  set f : ℝ → ENNReal := fun b => ENNReal.ofReal (1 / bidCDF μ w b) * Rf b with hf
  have hfm : Measurable f :=
    (ENNReal.measurable_ofReal.comp (measurable_const.div (bidCDF_mono μ w).measurable)).mul hRm
  have hBpos : ∀ b, g < b → 0 < bidCDF μ w b := fun b hb =>
    bidCDF_pos_of_top μ b (h.top_pos b hb) w
  have hR : ∫⁻ b in Ioi g, ENNReal.ofReal (rate μ w b) * Rf b =
      ∫⁻ p, (if g < p.2 then f p.2 else 0) ∂(μ w) := by
    rw [JLPotAB.ab_density μ g V h w f hfm]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun b _ => ?_)
    simp only [hf]
    rw [← mul_assoc, ← ENNReal.ofReal_mul ((bidCDF_mono μ w).deriv_nonneg), rate,
      div_eq_mul_one_div]
  rw [hR]
  -- a.e. differentiability of all bid CDFs at the bid
  have hdiff : ∀ᵐ p ∂(μ w), g < p.2 → ∀ k, DifferentiableAt ℝ (bidCDF μ k) p.2 := by
    set N := {b : ℝ | ∀ k, DifferentiableAt ℝ (bidCDF μ k) b} with hN
    have hNm : MeasurableSet N := by
      have : N = ⋂ k, {b | DifferentiableAt ℝ (bidCDF μ k) b} := by ext; simp [N]
      rw [this]; exact MeasurableSet.iInter (fun k => measurableSet_of_differentiableAt ℝ (bidCDF μ k))
    have hNae : ∀ᵐ b ∂(volume : Measure ℝ), b ∈ N :=
      ae_all_iff.2 (fun k => (bidCDF_mono μ k).ae_differentiableAt)
    have hz := JLPotAB.ab_density μ g V h w (Nᶜ.indicator 1) (measurable_one.indicator hNm.compl)
    have h0 : ∫⁻ b in Ioi g, ENNReal.ofReal (deriv (bidCDF μ w) b) * Nᶜ.indicator 1 b = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_restrict_of_ae hNae] with b hb
      rw [Set.indicator_of_notMem (show b ∉ Nᶜ from fun hc => hc hb), mul_zero]
    rw [h0] at hz
    have hm : Measurable (fun p : ℝ × ℝ =>
        if g < p.2 then Nᶜ.indicator (1 : ℝ → ENNReal) p.2 else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        ((measurable_one.indicator hNm.compl).comp measurable_snd) measurable_const
    have := (lintegral_eq_zero_iff hm).1 hz
    filter_upwards [this] with p hp hgp k
    simp only [Pi.zero_apply, hgp, if_true] at hp
    by_contra hk
    have hc : p.2 ∈ Nᶜ := fun hN' => hk (hN' k)
    rw [Set.indicator_of_mem hc] at hp
    simp at hp
  -- monotonicity, with `≤`
  have hmono' : ∀ᵐ p ∂(μ w), g < p.2 → ∀ᵐ q ∂(μ w), q.2 ≤ p.2 → q.1 ≤ p.1 := by
    filter_upwards [h.mono w] with p hp hgp
    have hna : ∀ᵐ q ∂(μ w), q.2 ≠ p.2 := by
      rw [ae_iff]; simpa using h.noatom w p.2 hgp
    filter_upwards [hp, hna] with q hq hq2 hle
    exact hq hgp (lt_of_le_of_ne hle hq2)
  refine lintegral_mono_ae ?_
  filter_upwards [ab_winner μ g V h w, hdiff, hmono', h.val w] with p hwin hd hmo hval
  by_cases hgp : g < p.2
  swap
  · simp [hgp]
  rw [if_pos hgp, if_pos hgp]
  -- the winner's value is at least ℓ(b)
  have hF : HasDerivAt (topCDF μ) (topCDF μ p.2 * srate μ p.2) p.2 := by
    have := hasDerivAt_prod_rate μ Finset.univ p.2 (fun k _ => hd hgp k)
      (fun k _ => (bidCDF_pos_of_top μ p.2 (h.top_pos p.2 hgp) k).ne')
    exact this
  have hFpos := h.top_pos p.2 hgp
  have h1 := hwin hgp _ hF
  have hS0 : 0 ≤ srate μ p.2 := Finset.sum_nonneg (fun k _ => rate_nonneg μ k p.2)
  have hvb : 0 ≤ p.1 - p.2 := by linarith [hval.2.2]
  have hone : 1 ≤ (p.1 - p.2) * srate μ p.2 := by
    have : topCDF μ p.2 * 1 ≤ topCDF μ p.2 * ((p.1 - p.2) * srate μ p.2) := by nlinarith
    exact le_of_mul_le_mul_left this hFpos
  have hSpos : 0 < srate μ p.2 := by
    rcases hS0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hone; simp at hone; linarith
  have hell : ell μ p.2 ≤ p.1 := by
    have : 1 / srate μ p.2 ≤ p.1 - p.2 := by rw [div_le_iff₀ hSpos]; linarith
    simp only [ell]; linarith
  have hGb : Measurable (fun y : Fin (n + 1) → ℝ × ℝ => if maxBid y ≤ p.2 then
        ENNReal.ofReal (max (maxVal y) (ell μ p.2) - max (ell μ p.2) (y w).1) else 0) :=
    hGm.comp (measurable_id.prodMk measurable_const)
  have hBL : ENNReal.ofReal (bidCDF μ w p.2) *
      ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
        ENNReal.ofReal (maxVal (Function.update y w p) - p.1) else 0) ∂(Measure.pi μ) ≤ Rf p.2 := by
    have e1 : ENNReal.ofReal (bidCDF μ w p.2) = μ w {q | q.2 ≤ p.2} :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [e1, mul_comm, ← lintegral_indicator_const (measurableSet_le measurable_snd measurable_const)]
    simp only [hRf]
    rw [pi_update μ w _ hGb]
    refine lintegral_mono_ae ?_
    filter_upwards [hmo hgp] with q hq
    by_cases hqb : q.2 ≤ p.2
    · rw [Set.indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.2 ≤ p.2} from hqb)]
      exact lintegral_mono (fun y => af_point y w p q p.2 (ell μ p.2) hell (hq hqb) hqb)
    · rw [Set.indicator_of_notMem (show q ∉ {q : ℝ × ℝ | q.2 ≤ p.2} from hqb)]
      exact zero_le
  have hB := hBpos p.2 hgp
  simp only [hf]
  calc _ = ENNReal.ofReal (1 / bidCDF μ w p.2) * (ENNReal.ofReal (bidCDF μ w p.2) *
        ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
          ENNReal.ofReal (maxVal (Function.update y w p) - p.1) else 0) ∂(Measure.pi μ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (one_div_nonneg.2 hB.le),
          one_div_mul_cancel hB.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right hBL _
