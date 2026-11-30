-- Prove2me | solution 1 for AvramDividend.BailOut.VP_Zq_harmonic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:53:34.036431+00:00
-- url     : https://prove2.me/submissions/40dc17a8-5b70-4d4d-b5bc-29350ee566b8

import Mathlib
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_a9.hex_ef.Thm_AvramDividend_Classical_avram_laplace_ae_zero_of_signed_20261026
import Theorems.hex_d5.hex_74.Thm_AvramDividend_Classical_avram_wave4_p3_generator_residual_continuousOn_compact_of_monotone_global_C2
import Theorems.hex_25.hex_52.Thm_AvramDividend_Classical_integrable_prod_of_slice_norm_quadratic_bound
import Theorems.hex_a9.hex_27.Thm_AvramDividend_Classical_levy_negative_jump_measure_sFinite
import Theorems.hex_1b.hex_64.Thm_AvramDividend_Classical_scaleFunction_generator_weighted_global_fubini_of_prod_integrable
import Theorems.hex_ed.hex_c1.Thm_AvramDividend_Classical_bv_weighted_jump_integrable_of_product_integrable
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_a0.hex_1f.Thm_AvramDividend_Classical_chat07_scale_weighted_deriv_integrable_positive_halfline
import Theorems.hex_5f.hex_43.Thm_AvramDividend_Classical_bv_scale_weighted_deriv_transform_of_boundary
import Theorems.hex_1c.hex_25.Thm_AvramDividend_Classical_psi_eventually_gt_of_standing
import Theorems.hex_1c.hex_76.Thm_AvramDividend_Classical_scaleFunction_monotone
import Theorems.hex_c1.hex_b8.Thm_AvramDividend_Classical_chat04_scale_zero_origin_of_unbounded_variation
import Theorems.hex_b8.hex_0c.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv
import Theorems.hex_92.hex_5a.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_contDiffOn_two_of_standing
import Theorems.hex_0e.hex_75.Thm_AvramDividend_Classical_avram_ja18g_original_large_negative_signed_mark_integrable
import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_5b.hex_dd.Thm_AvramDividend_BailOut_scale_basic_facts


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.L1Aux

lemma W_intervalIntegrable (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable W volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  apply hcont.mono
  intro x hx
  rw [uIcc_of_le ht] at hx
  exact hx.1

lemma Wbar_continuousOn (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Wbar W) (Icc 0 t) := by
  have := intervalIntegral.continuousOn_primitive_interval' (W_intervalIntegrable W hcont t ht)
    (left_mem_uIcc (a := (0:ℝ)) (b := t))
  rw [uIcc_of_le ht] at this
  exact this

lemma Wbar_hasDerivAt (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Wbar W) (W x) x := by
  have hca : ContinuousAt W x := hcont.continuousAt (Ici_mem_nhds hx)
  apply intervalIntegral.integral_hasDerivAt_right (W_intervalIntegrable W hcont x hx.le)
  · exact (hcont.mono (fun z hz => le_of_lt hz)).stronglyMeasurableAtFilter isOpen_Ioi x hx
  · exact hca

lemma lemma1_core (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y)
    (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x)
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ∀ a y, 0 < a → y ∈ Icc 0 a → Wbar W y / Wbar W a ≤ W y / W a := by
  have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
  -- Step 1: Wbar t * W' t ≤ W t ^ 2
  have key : ∀ t, 0 < t → Wbar W t * deriv W t ≤ W t ^ 2 := by
    intro t ht
    set r := W t / deriv W t with hr
    have hφmono : MonotoneOn (fun x => W x * r - Wbar W x) (Icc 0 t) := by
      have hderφ : ∀ x ∈ Ioo 0 t,
          HasDerivAt (fun x => W x * r - Wbar W x) (deriv W x * r - W x) x := by
        intro x hx
        exact ((hWd x hx.1).mul_const r).sub (Wbar_hasDerivAt W hcont x hx.1)
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · apply ContinuousOn.sub
        · exact (hcont.mono Icc_subset_Ici_self).mul continuousOn_const
        · exact Wbar_continuousOn W hcont t ht.le
      · rw [interior_Icc]
        intro x hx; exact (hderφ x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hderφ x hx).deriv]
        have h1 := hratio x t hx.1 hx.2.le
        have h2 := hd x hx.1
        have : W x = deriv W x * (W x / deriv W x) := by field_simp
        rw [this]
        have : deriv W x * (W x / deriv W x) ≤ deriv W x * r :=
          mul_le_mul_of_nonneg_left h1 h2.le
        linarith
    have := hφmono (left_mem_Icc.2 ht.le) (right_mem_Icc.2 ht.le) ht.le
    simp only at this
    have hW0 : Wbar W 0 = 0 := by simp [Wbar]
    rw [hW0] at this
    have h0 : 0 ≤ W 0 * r := mul_nonneg (hnn 0) (div_pos (hpos t ht) (hd t ht)).le
    have hle : Wbar W t ≤ W t * r := by linarith
    have hdt := hd t ht
    calc Wbar W t * deriv W t ≤ W t * r * deriv W t := mul_le_mul_of_nonneg_right hle hdt.le
      _ = W t ^ 2 := by rw [hr]; field_simp
  -- Step 2: Wbar / W is monotone on (0, ∞)
  have hgmono : MonotoneOn (fun x => Wbar W x / W x) (Ioi 0) := by
    have hderg : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => Wbar W x / W x)
        ((W x * W x - Wbar W x * deriv W x) / W x ^ 2) x := by
      intro x hx
      exact (Wbar_hasDerivAt W hcont x hx).div (hWd x hx) (hpos x hx).ne'
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro x hx; exact (hderg x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro x hx; exact (hderg x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hderg x hx).deriv]
      apply div_nonneg _ (sq_nonneg _)
      have := key x hx
      nlinarith
  intro a y ha hy
  have hWa := hpos a ha
  have hWbara : 0 < Wbar W a := by
    have := key a ha
    -- Wbar W a > 0 since W > 0 on (0, a]
    unfold Wbar
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (W_intervalIntegrable W hcont a ha.le)
      (fun z hz => hpos z hz.1) ha
  rcases hy.1.lt_or_eq with hy0 | hy0
  · have := hgmono hy0 ha hy.2
    simp only at this
    rw [div_le_div_iff₀ hWbara hWa]
    rw [div_le_div_iff₀ (hpos y hy0) hWa] at this
    linarith
  · rw [← hy0]
    have : Wbar W 0 = 0 := by simp [Wbar]
    rw [this, zero_div]
    exact div_nonneg (hnn 0) hWa.le

end AvramDividend.BailOut.L1Aux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.SCalc

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux

lemma Zq_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zq q W) (q * W x) x := by
  unfold Zq
  exact ((Wbar_hasDerivAt W hcont x hx).const_mul q).const_add 1

lemma Zq_continuousOn (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    ContinuousOn (Zq q W) (Icc 0 t) := by
  unfold Zq
  exact continuousOn_const.add (continuousOn_const.mul (Wbar_continuousOn W hcont t ht))

lemma Zbar_hasDerivAt (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (Zbar q W) (Zq q W x) x := by
  unfold Zbar
  have hii : IntervalIntegrable (Zq q W) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.le]; exact Zq_continuousOn q W hcont x hx.le
  have hcOn : ContinuousOn (Zq q W) (Ioi 0) := fun z hz =>
    (Zq_hasDerivAt q W hcont z hz).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hii
    (hcOn.stronglyMeasurableAtFilter isOpen_Ioi x hx) (Zq_hasDerivAt q W hcont x hx).continuousAt

/-- For `0 < y < d*`, `G(y) > 0`. -/
lemma Gfun_pos_below (q φ : ℝ) (W : ℝ → ℝ) (y : ℝ) (hy : 0 < y)
    (hlt : ENNReal.ofReal y < dStar q φ W) : 0 < Gfun q φ W y := by
  by_contra h
  push Not at h
  have : dStar q φ W ≤ ENNReal.ofReal y := by
    unfold dStar
    exact iInf₂_le_of_le y hy (iInf_le_of_le h le_rfl)
  exact absurd hlt (not_lt.2 this)

/-- `G` is continuous at every `a > 0` given continuity of `W'` on `(0,∞)`. -/
lemma Gfun_continuousAt (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (a : ℝ) (ha : 0 < a) :
    ContinuousAt (Gfun q φ W) a := by
  unfold Gfun
  have h1 : ContinuousAt (Zq q W) a := (Zq_hasDerivAt q W hcont a ha).continuousAt
  have h2 : ContinuousAt (deriv W) a := hdc.continuousAt (Ioi_mem_nhds ha)
  have h3 : ContinuousAt W a := hcont.continuousAt (Ici_mem_nhds ha)
  exact ((continuousAt_const.mul h1).sub continuousAt_const).mul h2 |>.sub
    (continuousAt_const.mul (h3.pow 2))

/-- If `0 < d* < ∞` then `G(d*) ≥ 0`. -/
lemma Gfun_dStar_nonneg (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (hfin : dStar q φ W ≠ ⊤)
    (hpos : 0 < (dStar q φ W).toReal) : 0 ≤ Gfun q φ W (dStar q φ W).toReal := by
  set a := (dStar q φ W).toReal with ha
  have hc := (Gfun_continuousAt q φ W hcont hdc a hpos).continuousWithinAt (s := Iio a)
  have hev : ∀ᶠ y in 𝓝[<] a, 0 < Gfun q φ W y := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
    apply Gfun_pos_below q φ W y hy.1
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hy.2
  exact ge_of_tendsto hc (hev.mono fun y hy => hy.le)

end AvramDividend.BailOut.SCalc



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.SCalc

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Derivative of the candidate `v̄_a` (for `a > 0`, `W(a) > 0`). -/
lemma vbar_hasDerivAt (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (W : ℝ → ℝ)
    (hcont : ContinuousOn W (Ici 0)) (a : ℝ) (ha : 0 < a) (hWa : 0 < W a) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (vbar Lv q φ W a)
      (if x ≤ a then φ * Zq q W x + q * W x * ((1 - φ * Zq q W a) / (q * W a)) else 1) x := by
  set K := (1 - φ * Zq q W a) / (q * W a) with hK
  set g1 : ℝ → ℝ := fun x => φ * (Zbar q W x + Lv.psiDerivZero / q) + Zq q W x * K with hg1
  set g2 : ℝ → ℝ := fun x => x - a + g1 a with hg2
  have hf1 : ∀ x, x ≤ a → vbar Lv q φ W a x = g1 x := fun x hx => by
    simp only [vbar, if_pos hx, hg1, hK]
  have hf2 : ∀ x, a ≤ x → vbar Lv q φ W a x = g2 x := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · simp only [vbar, if_neg (not_le.2 h), hg2, hg1, hK]
    · subst h; simp only [vbar, le_refl, if_true, hg2, hg1, hK]; ring
  have hd1 : ∀ x, 0 < x → HasDerivAt g1 (φ * Zq q W x + q * W x * K) x := fun x hx => by
    have := (((Zbar_hasDerivAt q W hcont x hx).add_const (Lv.psiDerivZero / q)).const_mul φ).add
      ((Zq_hasDerivAt q W hcont x hx).mul_const K)
    exact this
  have hd2 : ∀ x, HasDerivAt g2 1 x := fun x => by
    simpa [hg2] using ((hasDerivAt_id x).sub_const a).add_const (g1 a)
  rcases lt_trichotomy x a with hxa | hxa | hxa
  · rw [if_pos hxa.le]
    apply (hd1 x hx).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hxa] with y hy using hf1 y (le_of_lt hy)
  · subst hxa
    rw [if_pos le_rfl]
    have h1 : φ * Zq q W x + q * W x * K = 1 := by
      rw [hK]; field_simp; ring
    rw [h1]
    have hl : HasDerivWithinAt (vbar Lv q φ W x) 1 (Iic x) x := by
      have := (hd1 x hx).hasDerivWithinAt (s := Iic x)
      rw [h1] at this
      exact this.congr (fun y hy => hf1 y hy) (hf1 x le_rfl)
    have hr : HasDerivWithinAt (vbar Lv q φ W x) 1 (Ici x) x :=
      (hd2 x).hasDerivWithinAt.congr (fun y hy => hf2 y hy) (hf2 x le_rfl)
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [if_neg (not_le.2 hxa)]
    apply (hd2 x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hxa] with y hy using hf2 y (le_of_lt hy)

/-- Analytic core of Lemma 3(iv). -/
lemma vbar_concave_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    ConcaveOn ℝ (Ioi 0) (vbar Lv q φ W (dStar q φ W).toReal) := by
  set a := (dStar q φ W).toReal with ha_def
  rcases (ENNReal.toReal_nonneg (a := dStar q φ W)).lt_or_eq with ha | ha
  · -- 0 < a: then d* is finite
    have hfin : dStar q φ W ≠ ⊤ := by
      intro h; rw [h, ENNReal.toReal_top] at ha; exact lt_irrefl _ ha
    have hG := Gfun_dStar_nonneg q φ W hcont hdc hfin ha
    rw [← ha_def] at hG ha
    have hWa := hpos a ha
    have hWda := hd a ha
    set K := (1 - φ * Zq q W a) / (q * W a) with hK
    set D : ℝ → ℝ := fun x => if x ≤ a then φ * Zq q W x + q * W x * K else 1 with hD
    have hder : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (vbar Lv q φ W a) (D x) x := fun x hx =>
      vbar_hasDerivAt Lv q φ hq W hcont a ha hWa x hx
    have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
      (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
    -- D antitone on (0, a]
    have hanti1 : AntitoneOn (fun x => φ * Zq q W x + q * W x * K) (Ioc 0 a) := by
      have hd1 : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun x => φ * Zq q W x + q * W x * K)
          (φ * (q * W x) + q * deriv W x * K) x := fun x hx => by
        have := ((Zq_hasDerivAt q W hcont x hx).const_mul φ).add
          (((hWd x hx).const_mul q).mul_const K)
        exact this
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 a)
      · intro x hx; exact (hd1 x hx.1).continuousAt.continuousWithinAt
      · rw [interior_Ioc]; intro x hx
        exact (hd1 x hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]; intro x hx
        rw [(hd1 x hx.1).deriv]
        have hWx := hpos x hx.1
        have hWdx := hd x hx.1
        have hr := hratio x a hx.1 hx.2.le
        rw [div_le_div_iff₀ hWdx hWda] at hr
        -- G(a) ≥ 0 : (φ Z(a) - 1) W'(a) ≥ φ q W(a)^2
        unfold Gfun at hG
        have hqK : q * K = (1 - φ * Zq q W a) / W a := by
          rw [hK]; field_simp
        have e : φ * (q * W x) + q * deriv W x * K
            = (φ * q * W x * W a - (φ * Zq q W a - 1) * deriv W x) / W a := by
          rw [show q * deriv W x * K = deriv W x * (q * K) by ring, hqK]
          field_simp; ring
        rw [e]
        apply div_nonpos_of_nonpos_of_nonneg _ hWa.le
        -- φ q W x W a * W'a ≤ φ q W a^2 W'x ≤ (φZa-1) W'a W'x
        have h1 : φ * q * W x * W a * deriv W a ≤ φ * q * W a ^ 2 * deriv W x := by
          have := mul_le_mul_of_nonneg_left hr (show 0 ≤ φ * q * W a by positivity)
          nlinarith
        have h2 : φ * q * W a ^ 2 * deriv W x ≤ (φ * Zq q W a - 1) * deriv W a * deriv W x :=
          mul_le_mul_of_nonneg_right (by linarith) hWdx.le
        have h3 : (φ * q * W x * W a - (φ * Zq q W a - 1) * deriv W x) * deriv W a ≤ 0 := by
          nlinarith
        by_contra hc
        push Not at hc
        have := mul_pos hc hWda
        linarith
    have hDa : φ * Zq q W a + q * W a * K = 1 := by rw [hK]; field_simp; ring
    have hanti : AntitoneOn D (Ioi 0) := by
      intro x hx y hy hxy
      simp only [hD]
      by_cases hya : y ≤ a
      · rw [if_pos hya, if_pos (hxy.trans hya)]
        exact hanti1 ⟨hx, hxy.trans hya⟩ ⟨hy, hya⟩ hxy
      · rw [if_neg hya]
        by_cases hxa : x ≤ a
        · rw [if_pos hxa, ← hDa]
          exact hanti1 ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa
        · rw [if_neg hxa]
    apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    · intro x hx; exact (hder x hx).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; intro x hx; exact (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx y hy hxy
      rw [(hder x hx).deriv, (hder y hy).deriv]
      exact hanti hx hy hxy
  · -- a = 0: v̄_0 is affine on (0, ∞)
    have ha0 : a = 0 := by rw [ha_def]; exact ha.symm
    rw [ha0]
    refine ⟨convex_Ioi 0, fun x hx y hy s t hs ht hst => ?_⟩
    have hx' : ¬ x ≤ 0 := not_le.2 hx
    have hy' : ¬ y ≤ 0 := not_le.2 hy
    have hxy : ¬ s * x + t * y ≤ 0 := not_le.2 ((convex_Ioi (0:ℝ)) hx hy hs ht hst)
    simp only [smul_eq_mul]
    simp only [vbar, if_neg hx', if_neg hy', if_neg hxy]
    apply le_of_eq
    have : t = 1 - s := by linarith
    subst this; ring

end AvramDividend.BailOut.SCalc



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VPAux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma W_ii (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (a b : ℝ) : IntervalIntegrable W volume a b := by
  have h0 : ∀ t, IntervalIntegrable W volume 0 t := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · exact W_intervalIntegrable W hcont t ht
    · rw [intervalIntegrable_iff, uIoc_of_ge ht.le]
      have h1 : IntegrableOn W (Ioo t 0) volume :=
        (integrableOn_zero).congr_fun (fun y hy => (hneg y hy.2).symm) measurableSet_Ioo
      have h2 : IntegrableOn W {0} volume := by
        rw [integrableOn_singleton_iff]; right; simp
      rw [← Ioo_union_right ht]
      exact h1.union h2
  exact (h0 a).symm.trans (h0 b)

lemma Wbar_nonpos (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Wbar W y = 0 := by
  unfold Wbar
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0:ℝ) y → W x = (fun _ => (0:ℝ)) x := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0:ℝ))] with x hx hmem
    rw [uIoc_of_ge hy] at hmem
    have hx0 : x ≠ 0 := hx
    exact hneg x (lt_of_le_of_ne hmem.2 hx0)
  rw [intervalIntegral.integral_congr_ae h]
  simp

lemma Zq_nonpos (q : ℝ) (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Zq q W y = 1 := by
  unfold Zq; rw [Wbar_nonpos W hneg y hy]; ring

lemma Zbar_nonpos (q : ℝ) (W : ℝ → ℝ) (hneg : ∀ y, y < 0 → W y = 0) (y : ℝ) (hy : y ≤ 0) :
    Zbar q W y = y := by
  unfold Zbar
  have : Set.EqOn (Zq q W) (fun _ => (1:ℝ)) (uIcc 0 y) := by
    intro x hx
    rw [uIcc_of_ge hy] at hx
    exact Zq_nonpos q W hneg x hx.2
  rw [intervalIntegral.integral_congr this]
  simp

lemma Wbar_continuous (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Wbar W) :=
  intervalIntegral.continuous_primitive (W_ii W hcont hneg) 0

lemma Zq_continuous (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Zq q W) := by
  unfold Zq
  exact continuous_const.add (continuous_const.mul (Wbar_continuous W hcont hneg))

lemma Zbar_hasDerivAt' (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) (x : ℝ) : HasDerivAt (Zbar q W) (Zq q W x) x :=
  ((Zq_continuous q W hcont hneg).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma Zbar_continuous (q : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hneg : ∀ y, y < 0 → W y = 0) : Continuous (Zbar q W) :=
  continuous_iff_continuousAt.2 fun x => (Zbar_hasDerivAt' q W hcont hneg x).continuousAt

lemma Wbar_nonneg (W : ℝ → ℝ) (hnn : ∀ y, 0 ≤ W y) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ Wbar W y := by
  unfold Wbar
  exact intervalIntegral.integral_nonneg hy (fun x _ => hnn x)

/-- `G(d*) = 0` when `0 < d* < ∞`. -/
lemma Gfun_dStar_eq_zero (q φ : ℝ) (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0))
    (hdc : ContinuousOn (deriv W) (Ioi 0)) (hfin : dStar q φ W ≠ ⊤)
    (hpos : 0 < (dStar q φ W).toReal) : Gfun q φ W (dStar q φ W).toReal = 0 := by
  set a := (dStar q φ W).toReal with ha
  refine le_antisymm ?_ (Gfun_dStar_nonneg q φ W hcont hdc hfin hpos)
  by_contra hG
  push Not at hG
  have hc := Gfun_continuousAt q φ W hcont hdc a hpos
  have hev : ∀ᶠ y in 𝓝 a, 0 < Gfun q φ W y := hc.eventually (lt_mem_nhds hG)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp hev
  have hlt : dStar q φ W < ENNReal.ofReal (a + δ) := by
    rw [← ENNReal.ofReal_toReal hfin, ← ha]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hd : dStar q φ W = ⨅ (y : ℝ) (_ : 0 < y) (_ : Gfun q φ W y ≤ 0), ENNReal.ofReal y := rfl
  rw [hd] at hlt
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hy0, hy'⟩ := iInf_lt_iff.1 hy
  obtain ⟨hGy, hy''⟩ := iInf_lt_iff.1 hy'
  have hya : a ≤ y := by
    have : dStar q φ W ≤ ENNReal.ofReal y := by
      unfold dStar; exact iInf₂_le_of_le y hy0 (iInf_le_of_le hGy le_rfl)
    rw [ha]
    exact ENNReal.toReal_le_of_le_ofReal hy0.le this
  have hyd : y < a + δ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hy''
  have : dist y a < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  exact absurd hGy (not_le.2 (hδb this))

/-- The first four properties of `vbar_dstar_props`. -/
theorem vbar_props_core (Lv : SpectrallyNegativeLevy P 𝓕) (q φ : ℝ) (hq : 0 < q) (hφ : 1 < φ)
    (W : ℝ → ℝ) (hcont : ContinuousOn W (Ici 0)) (hneg : ∀ y, y < 0 → W y = 0)
    (hnn : ∀ y, 0 ≤ W y) (hpos : ∀ x, 0 < x → 0 < W x)
    (hd : ∀ x, 0 < x → 0 < deriv W x) (hdc : ContinuousOn (deriv W) (Ioi 0))
    (hratio : ∀ a b, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) :
    Continuous (vbar Lv q φ W (dStar q φ W).toReal) ∧
      (∀ x : ℝ, x ≤ 0 → vbar Lv q φ W (dStar q φ W).toReal x =
        vbar Lv q φ W (dStar q φ W).toReal 0 + φ * x) ∧
      ContDiffOn ℝ 2 (vbar Lv q φ W (dStar q φ W).toReal) (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 1 ≤ deriv (vbar Lv q φ W (dStar q φ W).toReal) x ∧
        deriv (vbar Lv q φ W (dStar q φ W).toReal) x ≤ φ) := by
  have hconc := vbar_concave_core Lv q φ hq hφ W hcont hpos hd hdc hratio
  set a := (dStar q φ W).toReal with ha_def
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hZqc := Zq_continuous q W hcont hneg
  have hZbc := Zbar_continuous q W hcont hneg
  -- continuity
  have hC : Continuous (vbar Lv q φ W a) := by
    unfold vbar
    apply Continuous.if_le
    · exact (continuous_const.mul (hZbc.add continuous_const)).add
        (hZqc.mul continuous_const)
    · exact (continuous_id.sub continuous_const).add continuous_const
    · exact continuous_id
    · exact continuous_const
    · intro x hx; rw [hx]; ring
  -- linear part
  have hlin : ∀ x : ℝ, x ≤ 0 → vbar Lv q φ W a x = vbar Lv q φ W a 0 + φ * x := by
    intro x hx
    have hxa : x ≤ a := hx.trans ha0
    simp only [vbar, if_pos hxa, if_pos ha0, Zbar_nonpos q W hneg x hx,
      Zq_nonpos q W hneg x hx, Zbar_nonpos q W hneg 0 le_rfl, Zq_nonpos q W hneg 0 le_rfl]
    ring
  refine ⟨hC, hlin, ?_⟩
  rcases ha0.lt_or_eq with ha | ha
  · -- case a > 0
    have hfin : dStar q φ W ≠ ⊤ := by
      intro h; rw [ha_def, h, ENNReal.toReal_top] at ha; exact lt_irrefl _ ha
    have hG : Gfun q φ W a = 0 := Gfun_dStar_eq_zero q φ W hcont hdc hfin ha
    have hWa := hpos a ha
    set K := (1 - φ * Zq q W a) / (q * W a) with hK
    set D : ℝ → ℝ := fun x => if x ≤ a then φ * Zq q W x + q * W x * K else 1 with hD
    have hder : ∀ x, 0 < x → HasDerivAt (vbar Lv q φ W a) (D x) x := fun x hx =>
      vbar_hasDerivAt Lv q φ hq W hcont a ha hWa x hx
    have hdv : ∀ x, 0 < x → deriv (vbar Lv q φ W a) x = D x := fun x hx => (hder x hx).deriv
    have hWd : ∀ x, 0 < x → HasDerivAt W (deriv W x) x := fun x hx =>
      (differentiableAt_of_deriv_ne_zero (hd x hx).ne').hasDerivAt
    have hDa : φ * Zq q W a + q * W a * K = 1 := by rw [hK]; field_simp; ring
    set g : ℝ → ℝ := fun x => φ * Zq q W x + q * W x * K with hg
    set e : ℝ → ℝ := fun x => φ * (q * W x) + q * deriv W x * K with he
    have hgd : ∀ x, 0 < x → HasDerivAt g (e x) x := fun x hx => by
      have := ((Zq_hasDerivAt q W hcont x hx).const_mul φ).add
        (((hWd x hx).const_mul q).mul_const K)
      exact this
    have hea : e a = 0 := by
      have h1 : e a = -(Gfun q φ W a) / W a := by
        simp only [he, Gfun, hK]; field_simp; ring
      rw [h1, hG]; simp
    set E : ℝ → ℝ := fun x => if x ≤ a then e x else 0 with hE
    have hDE : ∀ x, 0 < x → HasDerivAt D (E x) x := by
      intro x hx
      rcases lt_trichotomy x a with hxa | hxa | hxa
      · simp only [hE, if_pos hxa.le]
        apply (hgd x hx).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp only [hD, hg, if_pos (Set.mem_Iio.1 hy).le]
      · rw [hxa] at hx ⊢
        simp only [hE, if_pos le_rfl, hea]
        have hl : HasDerivWithinAt D 0 (Iic a) a := by
          have := (hgd a hx).hasDerivWithinAt (s := Iic a)
          rw [hea] at this
          exact this.congr (fun y hy => by simp only [hD, hg, if_pos (show y ≤ a from hy)])
            (by simp only [hD, hg, if_pos le_rfl])
        have hr : HasDerivWithinAt D 0 (Ici a) a := by
          have := (hasDerivAt_const a (1:ℝ)).hasDerivWithinAt (s := Ici a)
          refine this.congr (fun y hy => ?_) ?_
          · rcases (show a ≤ y from hy).lt_or_eq with h | h
            · simp only [hD, if_neg (not_le.2 h)]
            · subst h; simp only [hD, if_pos le_rfl]; exact hDa
          · simp only [hD, if_pos le_rfl]; exact hDa
        have := hl.union hr
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
      · simp only [hE, if_neg (not_le.2 hxa)]
        apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hxa] with y hy
        simp only [hD, if_neg (not_le.2 (Set.mem_Ioi.1 hy))]
    have hec : ∀ x, 0 < x → ContinuousAt e x := fun x hx => by
      have h1 : ContinuousAt W x := hcont.continuousAt (Ici_mem_nhds hx)
      have h2 : ContinuousAt (deriv W) x := hdc.continuousAt (Ioi_mem_nhds hx)
      simp only [he]
      exact (continuousAt_const.mul (continuousAt_const.mul h1)).add
        ((continuousAt_const.mul h2).mul continuousAt_const)
    have hEc : ContinuousOn E (Ioi 0) := by
      intro x hx
      apply ContinuousAt.continuousWithinAt
      have hx' : 0 < x := hx
      rcases lt_trichotomy x a with hxa | hxa | hxa
      · apply (hec x hx').congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hxa] with y hy
        simp only [hE, he, if_pos (Set.mem_Iio.1 hy).le]
      · rw [hxa] at hx' ⊢
        have hl : ContinuousWithinAt E (Iic a) a := by
          have := (hec a hx').continuousWithinAt (s := Iic a)
          exact this.congr (fun y hy => by simp only [hE, he, if_pos (show y ≤ a from hy)])
            (by simp only [hE, he, if_pos le_rfl])
        have hr : ContinuousWithinAt E (Ici a) a := by
          have := (continuousAt_const (x := a) (y := (0:ℝ))).continuousWithinAt (s := Ici a)
          refine this.congr (fun y hy => ?_) ?_
          · rcases (show a ≤ y from hy).lt_or_eq with h | h
            · simp only [hE, if_neg (not_le.2 h)]
            · subst h; simp only [hE, if_pos le_rfl, hea]
          · simp only [hE, if_pos le_rfl, hea]
        have := hl.union hr
        rwa [Iic_union_Ici, continuousWithinAt_univ] at this
      · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds hxa] with y hy
        simp only [hE, if_neg (not_le.2 (Set.mem_Ioi.1 hy))]
    have hD1 : ContDiffOn ℝ 1 D (Ioi 0) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hDE x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hEc.congr (fun x hx => (hDE x hx).deriv)
    refine ⟨?_, ?_⟩
    · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hder x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hD1.congr (fun x hx => hdv x hx)
    · intro x hx
      have hanti := hconc.antitoneOn_deriv (fun y hy => (hder y hy).differentiableAt)
      constructor
      · by_cases hxa : x ≤ a
        · have := hanti hx (show (0:ℝ) < a from ha) hxa
          rw [hdv a ha] at this
          simp only [hD, if_pos le_rfl] at this
          rw [hDa] at this
          exact this
        · rw [hdv x hx]; simp only [hD, if_neg hxa]; exact le_rfl
      · -- deriv ≤ φ: limit at 0+
        have hKneg : K ≤ 0 := by
          rw [hK]
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          have : 1 ≤ Zq q W a := by
            unfold Zq; have := Wbar_nonneg W hnn a ha.le; nlinarith
          nlinarith
        have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := by
          have h1 : ContinuousWithinAt W (Ioi 0) 0 :=
            (hcont 0 (Set.mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
          have h2 : ContinuousAt (Zq q W) 0 := hZqc.continuousAt
          simp only [hg]
          exact ((continuousAt_const.mul h2).continuousWithinAt.add
            ((continuousWithinAt_const.mul h1).mul continuousWithinAt_const))
        have hg0 : g 0 ≤ φ := by
          simp only [hg, Zq_nonpos q W hneg 0 le_rfl]
          have : q * W 0 * K ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hq.le (hnn 0)) hKneg
          linarith
        have hev : ∀ᶠ y in 𝓝[>] (0:ℝ), deriv (vbar Lv q φ W a) x ≤ g y := by
          filter_upwards [Ioo_mem_nhdsGT (lt_min hx ha)] with y hy
          have hy0 : 0 < y := hy.1
          have hyx : y ≤ x := hy.2.le.trans (min_le_left _ _)
          have hya : y ≤ a := hy.2.le.trans (min_le_right _ _)
          have := hanti hy0 hx hyx
          rw [hdv y hy0] at this
          simp only [hD, if_pos hya] at this
          exact this
        exact (ge_of_tendsto hlim hev).trans hg0
  · -- case a = 0: affine on (0, ∞)
    rw [← ha]
    set c := φ * (Zbar q W 0 + Lv.psiDerivZero / q) +
      Zq q W 0 * ((1 - φ * Zq q W 0) / (q * W 0)) with hc
    have heq : ∀ x, 0 < x → vbar Lv q φ W 0 x = x - 0 + c := fun x hx => by
      simp only [vbar, if_neg (not_le.2 hx), hc]
    have hderiv : ∀ x, 0 < x → HasDerivAt (vbar Lv q φ W 0) 1 x := fun x hx => by
      have : HasDerivAt (fun y : ℝ => y - 0 + c) 1 x := by
        simpa using ((hasDerivAt_id x).sub_const (0:ℝ)).add_const c
      apply this.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy using heq y hy
    refine ⟨?_, fun x hx => ?_⟩
    · have : ContDiffOn ℝ 2 (fun y : ℝ => y - 0 + c) (Ioi 0) := by fun_prop
      exact this.congr (fun x hx => heq x hx)
    · rw [(hderiv x hx).deriv]; exact ⟨le_rfl, hφ.le⟩

end AvramDividend.BailOut.VPAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VPAux

open AvramDividend.BailOut AvramDividend.BailOut.L1Aux AvramDividend.BailOut.SCalc

/-- `ν`-almost every `y` is negative. -/
lemma ae_neg (T : LevyTriplet) : ∀ᵐ y ∂T.ν, y < 0 := by
  rw [ae_iff]
  have : {a : ℝ | ¬ a < 0} = Ici 0 := by ext y; simp
  rw [this]; exact T.ν_nonneg_support

lemma min_sq_integrable (T : LevyTriplet) : Integrable (fun y : ℝ => min 1 (y ^ 2)) T.ν := by
  refine ⟨(by fun_prop : Continuous fun y : ℝ => min 1 (y ^ 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)]
  exact T.ν_levy

/-- Generic integrability of the generator integrand of a `C²` function which is bounded on
`(-∞, x]`. -/
lemma integrand_integrable (T : LevyTriplet) (f : ℝ → ℝ) (hcont : Continuous f) (x : ℝ)
    (hx : 0 < x) (hC2 : ContDiffOn ℝ 2 f (Ioi 0)) (B : ℝ) (hB : ∀ z, z ≤ x → |f z| ≤ B) :
    Integrable (fun y => f (x + y) - f x - (if |y| < 1 then deriv f x * y else 0)) T.ν := by
  have h21 : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := by
    have := hC2
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at this
    exact this.2.2
  have hfd : ∀ z, 0 < z → DifferentiableAt ℝ f z := fun z hz =>
    ((hC2.differentiableOn (by norm_num)) z hz).differentiableAt (Ioi_mem_nhds hz)
  have hf'd : ∀ z, 0 < z → DifferentiableAt ℝ (deriv f) z := fun z hz =>
    ((h21.differentiableOn (by norm_num)) z hz).differentiableAt (Ioi_mem_nhds hz)
  have hf''c : ContinuousOn (deriv (deriv f)) (Ioi 0) := by
    have := h21
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi, contDiffOn_zero] at this
    exact this.2.2
  set δ : ℝ := min (x / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδx : δ ≤ x / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hsub : Icc (x - δ) x ⊆ Ioi 0 := fun z hz => by
    simp only [mem_Ioi]; linarith [hz.1]
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := x - δ) (b := x)).exists_bound_of_continuousOn
    (hf''c.mono hsub)
  set M := max M0 0 with hM
  have hMb : ∀ z ∈ Icc (x - δ) x, ‖deriv (deriv f) z‖ ≤ M := fun z hz =>
    (hM0 z hz).trans (le_max_left _ _)
  have hM0' : 0 ≤ M := le_max_right _ _
  -- local Taylor bound
  have htay : ∀ y, -δ ≤ y → y ≤ 0 → |f (x + y) - f x - deriv f x * y| ≤ M * y ^ 2 := by
    intro y hy1 hy2
    set g : ℝ → ℝ := fun t => f (x + t) - f x - deriv f x * t with hg
    have hgd : ∀ t ∈ Icc y 0, HasDerivAt g (deriv f (x + t) - deriv f x) t := by
      intro t ht
      have h1 : HasDerivAt (fun t => f (x + t)) (deriv f (x + t)) t := by
        have := (hfd (x + t) (by linarith [ht.1])).hasDerivAt
        exact this.comp_const_add x t
      have := (h1.sub_const (f x)).sub ((hasDerivAt_id' t).const_mul (deriv f x))
      rw [mul_one] at this
      exact this
    have hgb : ∀ t ∈ Icc y 0, ‖deriv g t‖ ≤ M * |y| := by
      intro t ht
      rw [(hgd t ht).deriv]
      have hmem1 : x + t ∈ Icc (x - δ) x := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmem2 : x ∈ Icc (x - δ) x := ⟨by linarith, le_rfl⟩
      have := (convex_Icc (x - δ) x).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hf'd z (hsub hz)) hMb hmem2 hmem1
      calc ‖deriv f (x + t) - deriv f x‖ ≤ M * ‖x + t - x‖ := this
        _ ≤ M * |y| := by
          apply mul_le_mul_of_nonneg_left _ hM0'
          rw [Real.norm_eq_abs, show x + t - x = t by ring]
          rw [abs_of_nonpos ht.2, abs_of_nonpos (hy2)]; linarith [ht.1]
    have := (convex_Icc y 0).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hgd t ht).differentiableAt) hgb ⟨le_rfl, hy2⟩ ⟨hy2, le_rfl⟩
    have hg0 : g 0 = 0 := by simp [hg]
    rw [hg0, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs] at this
    simp only [hg] at this
    have h0y : |0 - y| = |y| := by rw [zero_sub, abs_neg]
    rw [h0y] at this
    calc |f (x + y) - f x - deriv f x * y| ≤ M * |y| * |y| := this
      _ = M * y ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
  set C2 := 2 * B + |deriv f x| with hC2def
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x le_rfl)
  set C := M + C2 / δ ^ 2 with hCdef
  refine Integrable.mono' ((min_sq_integrable T).const_mul C) ?_ ?_
  · have hm : Measurable (fun y : ℝ => if |y| < 1 then deriv f x * y else 0) :=
      Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
        (by fun_prop) measurable_const
    exact (((hcont.comp (continuous_const.add continuous_id)).measurable.sub
      measurable_const).sub hm).aestronglyMeasurable
  · filter_upwards [ae_neg T] with y hy
    rw [Real.norm_eq_abs]
    by_cases hyd : -δ ≤ y
    · have hy1 : |y| < 1 := by rw [abs_lt]; constructor <;> linarith
      rw [if_pos hy1]
      have h1 := htay y hyd hy.le
      have h2 : min 1 (y ^ 2) = y ^ 2 := by
        apply min_eq_right; nlinarith
      rw [h2]
      have : M * y ^ 2 ≤ C * y ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
        simp only [hCdef]; have : 0 ≤ C2 / δ ^ 2 := by positivity
        linarith
      linarith
    · push Not at hyd
      have hfy := hB (x + y) (by linarith)
      have hfx := hB x le_rfl
      have hif : |(if |y| < 1 then deriv f x * y else 0)| ≤ |deriv f x| := by
        split_ifs with h
        · rw [abs_mul]; nlinarith [abs_nonneg (deriv f x)]
        · simp
      have hbd : |f (x + y) - f x - (if |y| < 1 then deriv f x * y else 0)| ≤ C2 := by
        calc _ ≤ |f (x + y)| + |f x| + |(if |y| < 1 then deriv f x * y else 0)| := by
              have := abs_sub (f (x + y) - f x) (if |y| < 1 then deriv f x * y else 0)
              have := abs_sub (f (x + y)) (f x)
              linarith
          _ ≤ C2 := by simp only [hC2def]; linarith
      have hmin : δ ^ 2 ≤ min 1 (y ^ 2) := by
        apply le_min
        · nlinarith
        · nlinarith
      have hC2nn : 0 ≤ C2 := by simp only [hC2def]; positivity
      have : C2 ≤ C2 / δ ^ 2 * min 1 (y ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hmin hC2nn
      have : C2 / δ ^ 2 * min 1 (y ^ 2) ≤ C * min 1 (y ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simp only [hCdef]; linarith
      linarith

end AvramDividend.BailOut.VPAux



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace VPClassical

open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The primitive `G(z) = ∫_0^z g`. -/
noncomputable def prim (g : ℝ → ℝ) (z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, g t

lemma ae_ne_zero : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 :=
  compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))

lemma prim_nonpos (g : ℝ → ℝ) (hg0 : ∀ x < 0, g x = 0) (z : ℝ) (hz : z ≤ 0) : prim g z = 0 := by
  unfold prim
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0:ℝ) z → g x = (fun _ => (0:ℝ)) x := by
    filter_upwards [ae_ne_zero] with x hx hmem
    rw [uIoc_of_ge hz] at hmem
    exact hg0 x (lt_of_le_of_ne hmem.2 hx)
  rw [intervalIntegral.integral_congr_ae h]
  simp

lemma prim_continuous (g : ℝ → ℝ) (hgi : ∀ a b, IntervalIntegrable g volume a b) :
    Continuous (prim g) :=
  intervalIntegral.continuous_primitive hgi 0

lemma prim_sub (g : ℝ → ℝ) (hgi : ∀ a b, IntervalIntegrable g volume a b) (a b : ℝ) :
    prim g b - prim g a = ∫ t in a..b, g t := by
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left (hgi 0 b) (hgi 0 a)]

lemma prim_monotone (g : ℝ → ℝ) (hgi : ∀ a b, IntervalIntegrable g volume a b)
    (hnn : ∀ x, 0 ≤ g x) : Monotone (prim g) := by
  intro a b hab
  have := prim_sub g hgi a b
  have h2 : 0 ≤ ∫ t in a..b, g t := intervalIntegral.integral_nonneg hab (fun x _ => hnn x)
  linarith

lemma prim_nonneg (g : ℝ → ℝ) (hgi : ∀ a b, IntervalIntegrable g volume a b)
    (hnn : ∀ x, 0 ≤ g x) (hg0 : ∀ x < 0, g x = 0) (z : ℝ) : 0 ≤ prim g z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [prim_nonpos g hg0 z hz]
  · have := prim_monotone g hgi hnn hz.le
    rwa [prim_nonpos g hg0 0 le_rfl] at this

lemma prim_hasDerivAt (g : ℝ → ℝ) (hgi : ∀ a b, IntervalIntegrable g volume a b)
    (hgm : Measurable g) (x : ℝ) (hc : ContinuousAt g x) :
    HasDerivAt (prim g) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hgi 0 x)
    hgm.stronglyMeasurable.stronglyMeasurableAtFilter hc

/-- Laplace transform of a shift by `y ≤ 0` of a function vanishing on `(-∞,0)`. -/
lemma shift_laplace (f : ℝ → ℝ) (θ y : ℝ) (hy : y ≤ 0) (hf0 : ∀ x < 0, f x = 0)
    (hint : IntegrableOn (fun x => Real.exp (-(θ * x)) * f x) (Ioi 0)) :
    IntegrableOn (fun x => Real.exp (-(θ * x)) * f (x + y)) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * f (x + y) =
      Real.exp (θ * y) * ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * f x := by
  set g : ℝ → ℝ := fun x => Real.exp (-(θ * x)) * f x with hgdef
  have hg0 : ∀ x < 0, g x = 0 := fun x hx => by simp [g, hf0 x hx]
  have hgI : Integrable g := by
    have : Integrable ((Ioi (0:ℝ)).indicator g) :=
      (integrable_indicator_iff measurableSet_Ioi).2 hint
    refine this.congr ?_
    filter_upwards [ae_ne_zero] with x hx
    by_cases h : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
    · have hx' : x < 0 := lt_of_le_of_ne (not_lt.1 h) hx
      rw [indicator_of_notMem (show x ∉ Ioi (0:ℝ) from h), hg0 x hx']
  have hsh : ∀ x, Real.exp (-(θ * x)) * f (x + y) = Real.exp (θ * y) * g (x + y) := by
    intro x; simp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hgI' : Integrable (fun x => Real.exp (-(θ * x)) * f (x + y)) := by
    simp_rw [hsh]; exact (hgI.comp_add_right y).const_mul _
  refine ⟨hgI'.integrableOn, ?_⟩
  have h1 : ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * f (x + y) =
      ∫ x, Real.exp (-(θ * x)) * f (x + y) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_ne_zero] with x hx hxs
    have : x < 0 := lt_of_le_of_ne (not_lt.1 hxs) hx
    rw [hf0 (x + y) (by linarith), mul_zero]
  have h2 : ∫ x in Ioi (0:ℝ), g x = ∫ x, g x := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ae_ne_zero] with x hx hxs
    exact hg0 x (lt_of_le_of_ne (not_lt.1 hxs) hx)
  rw [h1, h2]
  simp_rw [hsh]
  rw [integral_const_mul, integral_add_right_eq_self (fun x => g x) y]

/-- The fixed-jump Laplace transform of the generator integrand of a primitive. -/
lemma prim_fixed_jump (g : ℝ → ℝ) (θ y : ℝ) (hθ : 0 < θ) (hy : y ≤ 0)
    (hg0 : ∀ x < 0, g x = 0)
    (hint : IntegrableOn (fun x => Real.exp (-(θ * x)) * g x) (Ioi 0))
    (hderiv : ∀ x, 0 < x → deriv (prim g) x = g x) :
    IntegrableOn (fun x => Real.exp (-(θ * x)) *
      SpectrallyNegativeLevy.generatorIntegrand (prim g) x y) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) *
      SpectrallyNegativeLevy.generatorIntegrand (prim g) x y =
      (Real.exp (θ * y) - 1 - θ * (y * (Ioo (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) y)) *
        ((∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x) / θ) := by
  set k : ℝ := y * (Ioo (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) y with hk
  set Lg := ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x with hLg
  have hP := positive_laplace_interval_primitive_real g θ hθ hint
  have hG0 : ∀ x < 0, prim g x = 0 := fun x hx => prim_nonpos g hg0 x hx.le
  have hPint : IntegrableOn (fun x => Real.exp (-(θ * x)) * prim g x) (Ioi 0) := hP.1
  have hS := shift_laplace (prim g) θ y hy hG0 hPint
  have heq : EqOn (fun x => Real.exp (-(θ * x)) *
      SpectrallyNegativeLevy.generatorIntegrand (prim g) x y)
      (fun x => (Real.exp (-(θ * x)) * prim g (x + y) - Real.exp (-(θ * x)) * prim g x) -
        k * (Real.exp (-(θ * x)) * g x)) (Ioi 0) := by
    intro x hx
    simp only [SpectrallyNegativeLevy.generatorIntegrand, hderiv x hx, hk]
    simp only [indicator, Pi.one_apply]
    split_ifs <;> ring
  have hI2 : IntegrableOn (fun x => (Real.exp (-(θ * x)) * prim g (x + y) -
      Real.exp (-(θ * x)) * prim g x) - k * (Real.exp (-(θ * x)) * g x)) (Ioi 0) :=
    (hS.1.sub hPint).sub (hint.const_mul k)
  refine ⟨hI2.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  have hA : IntegrableOn (fun x => Real.exp (-(θ * x)) * prim g (x + y) -
      Real.exp (-(θ * x)) * prim g x) (Ioi 0) := hS.1.sub hPint
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hA
    (hint.const_mul k), integral_sub hS.1 hPint, integral_const_mul, hS.2]
  have : ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * prim g x = Lg / θ := hP.2
  rw [this]
  field_simp
  ring

/-- Joint measurability of the weighted generator integrand. -/
lemma gi_measurable (G : ℝ → ℝ) (hG : Continuous G) (θ : ℝ) :
    Measurable (fun p : ℝ × ℝ => Real.exp (-(θ * p.1)) *
      SpectrallyNegativeLevy.generatorIntegrand G p.1 p.2) := by
  unfold SpectrallyNegativeLevy.generatorIntegrand
  have h1 : Measurable (fun p : ℝ × ℝ => G (p.1 + p.2)) :=
    hG.measurable.comp (measurable_fst.add measurable_snd)
  have h2 : Measurable (fun p : ℝ × ℝ => G p.1) := hG.measurable.comp measurable_fst
  have h3 : Measurable (fun p : ℝ × ℝ => deriv G p.1) := (measurable_deriv G).comp measurable_fst
  have h4 : Measurable (fun p : ℝ × ℝ => (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) p.2) :=
    (measurable_const.indicator measurableSet_Ioo).comp measurable_snd
  have h5 : Measurable (fun p : ℝ × ℝ => Real.exp (-(θ * p.1))) := by fun_prop
  exact h5.mul ((h1.sub h2).sub ((h3.mul measurable_snd).mul h4))

/-- Slice bound for the weighted generator integrand of the primitive of a nondecreasing
nonnegative function. -/
lemma prim_section_bound (g : ℝ → ℝ) (θ y : ℝ) (hθ : 0 < θ) (hy : y < 0)
    (hg0 : ∀ x < 0, g x = 0) (hnn : ∀ x, 0 ≤ g x) (hmono : Monotone g)
    (hint : IntegrableOn (fun x => Real.exp (-(θ * x)) * g x) (Ioi 0))
    (hderiv : ∀ x, 0 < x → deriv (prim g) x = g x) :
    IntegrableOn (fun x => Real.exp (-(θ * x)) *
      |SpectrallyNegativeLevy.generatorIntegrand (prim g) x y|) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) *
      |SpectrallyNegativeLevy.generatorIntegrand (prim g) x y| ≤
      (θ * (∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x) +
        (∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x) / θ) * min 1 (y ^ 2) := by
  set Lg := ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x with hLg
  have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hmono.intervalIntegrable
  have hLg0 : 0 ≤ Lg := setIntegral_nonneg measurableSet_Ioi
    (fun x _ => mul_nonneg (Real.exp_pos _).le (hnn x))
  have hGc := prim_continuous g hgi
  have hmeasF : Measurable (fun x => Real.exp (-(θ * x)) *
      |SpectrallyNegativeLevy.generatorIntegrand (prim g) x y|) := by
    have h3 : Measurable (fun x : ℝ => SpectrallyNegativeLevy.generatorIntegrand (prim g) x y) := by
      unfold SpectrallyNegativeLevy.generatorIntegrand
      exact ((hGc.measurable.comp (measurable_id.add measurable_const)).sub hGc.measurable).sub
        (((measurable_deriv _).mul measurable_const).mul measurable_const)
    exact (by fun_prop : Measurable (fun x : ℝ => Real.exp (-(θ * x)))).mul h3.abs
  have hP := positive_laplace_interval_primitive_real g θ hθ hint
  have hGnn := prim_nonneg g hgi hnn hg0
  -- increment bounds
  have hinc : ∀ x, (-y) * g (x + y) ≤ prim g x - prim g (x + y) ∧
      prim g x - prim g (x + y) ≤ (-y) * g x := by
    intro x
    rw [prim_sub g hgi]
    have hle : x + y ≤ x := by linarith
    constructor
    · have := intervalIntegral.integral_mono_on hle (intervalIntegrable_const)
        (hgi (x + y) x) (fun t ht => hmono ht.1)
      simp at this; nlinarith [this]
    · have := intervalIntegral.integral_mono_on hle (hgi (x + y) x) (intervalIntegrable_const)
        (fun t ht => hmono ht.2)
      simp at this; nlinarith [this]
  by_cases hsmall : -1 < y
  · have hind : (Ioo (-1:ℝ) 1).indicator (1 : ℝ → ℝ) y = 1 := by
      rw [indicator_of_mem (show y ∈ Ioo (-1:ℝ) 1 from ⟨hsmall, by linarith⟩)]; rfl
    have hpt : ∀ x ∈ Ioi (0:ℝ), Real.exp (-(θ * x)) *
        |SpectrallyNegativeLevy.generatorIntegrand (prim g) x y| ≤
        (-y) * (Real.exp (-(θ * x)) * g x - Real.exp (-(θ * x)) * g (x + y)) := by
      intro x hx
      simp only [SpectrallyNegativeLevy.generatorIntegrand, hderiv x hx, hind, mul_one]
      obtain ⟨h1, h2⟩ := hinc x
      have habs : |prim g (x + y) - prim g x - g x * y| ≤ (-y) * (g x - g (x + y)) := by
        rw [abs_le]; constructor <;> nlinarith
      have he := (Real.exp_pos (-(θ * x))).le
      calc Real.exp (-(θ * x)) * |prim g (x + y) - prim g x - g x * y|
          ≤ Real.exp (-(θ * x)) * ((-y) * (g x - g (x + y))) :=
            mul_le_mul_of_nonneg_left habs he
        _ = _ := by ring
    have hS := shift_laplace g θ y hy.le hg0 hint
    have hBI : IntegrableOn (fun x => (-y) * (Real.exp (-(θ * x)) * g x -
        Real.exp (-(θ * x)) * g (x + y))) (Ioi 0) := (hint.sub hS.1).const_mul _
    have hFI : IntegrableOn (fun x => Real.exp (-(θ * x)) *
        |SpectrallyNegativeLevy.generatorIntegrand (prim g) x y|) (Ioi 0) := by
      refine Integrable.mono' hBI hmeasF.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
      exact hpt x hx
    refine ⟨hFI, ?_⟩
    calc _ ≤ ∫ x in Ioi (0:ℝ), (-y) * (Real.exp (-(θ * x)) * g x -
          Real.exp (-(θ * x)) * g (x + y)) := setIntegral_mono_on hFI hBI measurableSet_Ioi hpt
      _ = (-y) * (Lg - Real.exp (θ * y) * Lg) := by
          rw [integral_const_mul, integral_sub hint hS.1, hS.2]
      _ ≤ θ * Lg * y ^ 2 := by
          have he : 1 - Real.exp (θ * y) ≤ -(θ * y) := by
            have := Real.add_one_le_exp (θ * y); linarith
          have : (-y) * (Lg - Real.exp (θ * y) * Lg) = (-y) * Lg * (1 - Real.exp (θ * y)) := by ring
          rw [this]
          have hyL : 0 ≤ (-y) * Lg := mul_nonneg (by linarith) hLg0
          calc (-y) * Lg * (1 - Real.exp (θ * y)) ≤ (-y) * Lg * (-(θ * y)) :=
                mul_le_mul_of_nonneg_left he hyL
            _ = θ * Lg * y ^ 2 := by ring
      _ ≤ _ := by
          have hmin : min 1 (y ^ 2) = y ^ 2 := min_eq_right (by nlinarith)
          rw [hmin]
          have : 0 ≤ Lg / θ * y ^ 2 := by positivity
          nlinarith
  · push Not at hsmall
    have hind : (Ioo (-1:ℝ) 1).indicator (1 : ℝ → ℝ) y = 0 := by
      rw [indicator_of_notMem (show y ∉ Ioo (-1:ℝ) 1 from fun h => by linarith [h.1])]
    have hpt : ∀ x ∈ Ioi (0:ℝ), Real.exp (-(θ * x)) *
        |SpectrallyNegativeLevy.generatorIntegrand (prim g) x y| ≤
        Real.exp (-(θ * x)) * prim g x := by
      intro x hx
      simp only [SpectrallyNegativeLevy.generatorIntegrand, hind, mul_zero, sub_zero]
      obtain ⟨h1, h2⟩ := hinc x
      have hy0 := hGnn (x + y)
      have habs : |prim g (x + y) - prim g x| ≤ prim g x := by
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg (show 0 ≤ -y by linarith) (hnn (x + y))]
      exact mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    have hFI : IntegrableOn (fun x => Real.exp (-(θ * x)) *
        |SpectrallyNegativeLevy.generatorIntegrand (prim g) x y|) (Ioi 0) := by
      refine Integrable.mono' hP.1 hmeasF.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
      exact hpt x hx
    refine ⟨hFI, ?_⟩
    calc _ ≤ ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * prim g x :=
          setIntegral_mono_on hFI hP.1 measurableSet_Ioi hpt
      _ = Lg / θ := hP.2
      _ ≤ _ := by
          have hmin : min 1 (y ^ 2) = 1 := min_eq_left (by nlinarith)
          rw [hmin, mul_one]
          have : 0 ≤ θ * Lg := mul_nonneg hθ.le hLg0
          linarith

/-- Product integrability of the weighted generator integrand of a primitive. -/
lemma prim_prod_integrable (X : SpectrallyNegativeLevy P 𝓕) (g : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hg0 : ∀ x < 0, g x = 0) (hnn : ∀ x, 0 ≤ g x) (hmono : Monotone g)
    (hint : IntegrableOn (fun x => Real.exp (-(θ * x)) * g x) (Ioi 0))
    (hderiv : ∀ x, 0 < x → deriv (prim g) x = g x) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-(θ * p.1)) *
        SpectrallyNegativeLevy.generatorIntegrand (prim g) p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (X.ν.restrict (Iio (0 : ℝ)))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ν : Measure ℝ := X.ν.restrict (Iio (0 : ℝ))
  haveI : SFinite ν := levy_negative_jump_measure_sFinite X
  have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hmono.intervalIntegrable
  have hGc := prim_continuous g hgi
  set Lg := ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x with hLg
  set C : ℝ := θ * Lg + Lg / θ with hC
  have hsm := gi_measurable (prim g) hGc θ
  let f : ℝ × ℝ → ℝ := fun p => Real.exp (-(θ * p.1)) *
    |SpectrallyNegativeLevy.generatorIntegrand (prim g) p.1 p.2|
  have hfm : Measurable f := by
    have : f = fun p => |Real.exp (-(θ * p.1)) *
        SpectrallyNegativeLevy.generatorIntegrand (prim g) p.1 p.2| := by
      funext p; simp only [f, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [this]; exact hsm.abs
  have hfnorm (p : ℝ × ℝ) : ‖f p‖ = f p := by
    simp only [f, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
  have hnorm_meas : AEStronglyMeasurable (fun y : ℝ => ∫ x, ‖f (x,y)‖ ∂μ) ν :=
    (StronglyMeasurable.integral_prod_left (μ := μ) hfm.norm.stronglyMeasurable).aestronglyMeasurable
  have hminfull : Integrable (fun y : ℝ => min 1 (y ^ 2)) X.ν := by
    have hm : AEStronglyMeasurable (fun y : ℝ => min 1 (y ^ 2)) X.ν := by fun_prop
    have hnn' : 0 ≤ᵐ[X.ν] (fun y : ℝ => min 1 (y ^ 2)) := by
      filter_upwards with y; positivity
    exact (lintegral_ofReal_ne_top_iff_integrable hm hnn').mp (ne_of_lt X.ν_integrable)
  have hmin : Integrable (fun y : ℝ => min 1 (y ^ 2)) ν :=
    hminfull.mono_measure Measure.restrict_le_self
  have hneg : ∀ᵐ y ∂ν, y < 0 := by
    simpa only [ν, mem_Iio] using (ae_restrict_mem measurableSet_Iio :
      ∀ᵐ y : ℝ ∂(X.ν.restrict (Iio (0 : ℝ))), y ∈ Iio (0 : ℝ))
  have hsections : ∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ := by
    filter_upwards [hneg] with y hy
    exact (prim_section_bound g θ y hθ hy hg0 hnn hmono hint hderiv).1
  have hdom : ∀ᵐ y ∂ν, (∫ x, ‖f (x,y)‖ ∂μ) ≤ C * min 1 (y ^ 2) := by
    filter_upwards [hneg] with y hy
    have hs := (prim_section_bound g θ y hθ hy hg0 hnn hmono hint hderiv).2
    calc (∫ x, ‖f (x,y)‖ ∂μ) = ∫ x, f (x,y) ∂μ := by
          apply integral_congr_ae; filter_upwards with x; exact hfnorm (x,y)
      _ ≤ C * min 1 (y ^ 2) := hs
  have habs : Integrable f (μ.prod ν) :=
    integrable_prod_of_slice_norm_quadratic_bound μ ν f C hfm.aestronglyMeasurable hsections
      hnorm_meas hmin hdom
  refine habs.mono' hsm.aestronglyMeasurable ?_
  filter_upwards with p
  simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact le_rfl

end VPClassical



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace VPClassical

open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The Laplace transform of `(Γ - q) G` for a primitive `G` of a nondecreasing function. -/
lemma prim_residual_laplace (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (g h : ℝ → ℝ) (θ : ℝ)
    (hθ : 0 < θ) (hg0 : ∀ x < 0, g x = 0) (hnn : ∀ x, 0 ≤ g x) (hmono : Monotone g)
    (hint : IntegrableOn (fun x => Real.exp (-(θ * x)) * g x) (Ioi 0))
    (hderiv : ∀ x, 0 < x → deriv (prim g) x = g x)
    (h2 : ∀ x, 0 < x → iteratedDeriv 2 (prim g) x = h x)
    (hhint : IntegrableOn (fun x => Real.exp (-(θ * x)) * h x) (Ioi 0)) :
    IntegrableOn (fun x => Real.exp (-(θ * x)) *
      (X.generator (prim g) x - q * prim g x)) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * (X.generator (prim g) x - q * prim g x) =
      X.σ ^ 2 / 2 * (∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * h x) +
      X.c * (∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x) +
      (∫ y in Iio (0 : ℝ), Real.exp (θ * y) - 1 -
          θ * (y * (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y) ∂X.ν) *
        ((∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x) / θ) -
      q * ((∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x) / θ) := by
  set Lg := ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * g x with hLg
  set Lh := ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * h x with hLh
  set K : ℝ → ℝ := fun x => ∫ y in Iio (0 : ℝ),
    SpectrallyNegativeLevy.generatorIntegrand (prim g) x y ∂X.ν with hK
  have hprod := prim_prod_integrable X g θ hθ hg0 hnn hmono hint hderiv
  have hKint : IntegrableOn (fun x => Real.exp (-(θ * x)) * K x) (Ioi 0) :=
    bv_weighted_jump_integrable_of_product_integrable X θ (prim g) hprod
  have hP := positive_laplace_interval_primitive_real g θ hθ hint
  have hPint : IntegrableOn (fun x => Real.exp (-(θ * x)) * prim g x) (Ioi 0) := hP.1
  have hPval : ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * prim g x = Lg / θ := hP.2
  have heq : EqOn (fun x => Real.exp (-(θ * x)) * (X.generator (prim g) x - q * prim g x))
      (fun x => X.σ ^ 2 / 2 * (Real.exp (-(θ * x)) * h x) +
        X.c * (Real.exp (-(θ * x)) * g x) + Real.exp (-(θ * x)) * K x -
        q * (Real.exp (-(θ * x)) * prim g x)) (Ioi 0) := by
    intro x hx
    simp only [SpectrallyNegativeLevy.generator, h2 x hx, hderiv x hx, hK]
    ring
  have hI1 : IntegrableOn (fun x => X.σ ^ 2 / 2 * (Real.exp (-(θ * x)) * h x)) (Ioi 0) :=
    hhint.const_mul _
  have hI2 : IntegrableOn (fun x => X.c * (Real.exp (-(θ * x)) * g x)) (Ioi 0) :=
    hint.const_mul _
  have hI4 : IntegrableOn (fun x => q * (Real.exp (-(θ * x)) * prim g x)) (Ioi 0) :=
    hPint.const_mul _
  have hI12 : IntegrableOn (fun x => X.σ ^ 2 / 2 * (Real.exp (-(θ * x)) * h x) +
      X.c * (Real.exp (-(θ * x)) * g x)) (Ioi 0) := hI1.add hI2
  have hI123 : IntegrableOn (fun x => X.σ ^ 2 / 2 * (Real.exp (-(θ * x)) * h x) +
      X.c * (Real.exp (-(θ * x)) * g x) + Real.exp (-(θ * x)) * K x) (Ioi 0) := hI12.add hKint
  have hall : IntegrableOn (fun x => X.σ ^ 2 / 2 * (Real.exp (-(θ * x)) * h x) +
      X.c * (Real.exp (-(θ * x)) * g x) + Real.exp (-(θ * x)) * K x -
      q * (Real.exp (-(θ * x)) * prim g x)) (Ioi 0) := hI123.sub hI4
  refine ⟨hall.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  -- the jump part
  have hJ : ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * K x =
      (∫ y in Iio (0 : ℝ), Real.exp (θ * y) - 1 -
          θ * (y * (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y) ∂X.ν) * (Lg / θ) := by
    rw [scaleFunction_generator_weighted_global_fubini_of_prod_integrable X (prim g) θ hprod]
    rw [setIntegral_congr_fun measurableSet_Iio (fun y hy =>
      (prim_fixed_jump g θ y hθ (le_of_lt hy) hg0 hint hderiv).2)]
    rw [integral_mul_const]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hI123 hI4,
    integral_add hI12 hKint, integral_add hI1 hI2, integral_const_mul, integral_const_mul,
    integral_const_mul, hJ, hPval]

/-- Pointwise identification of the residual from its Laplace transforms. -/
lemma residual_pointwise (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (G p : ℝ → ℝ)
    (hGnn : ∀ z, 0 ≤ G z) (hGmono : Monotone G) (hGc : Continuous G)
    (hC2 : ContDiffOn ℝ 2 G (Ioi 0)) (hp : Continuous p) (b : ℝ)
    (hLap : ∀ θ : ℝ, b < θ →
      IntegrableOn (fun x => Real.exp (-(θ * x)) * (X.generator G x - q * G x - p x)) (Ioi 0) ∧
      ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * (X.generator G x - q * G x - p x) = 0) :
    ∀ x, 0 < x → X.generator G x - q * G x = p x := by
  set R : ℝ → ℝ := fun z => X.generator G z - q * G z - p z with hR
  have haeR : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))), R z = 0 :=
    avram_laplace_ae_zero_of_signed_20261026 R b hLap
  intro x hx
  set a : ℝ := x + 1 with ha
  have hxa : x < a := by linarith
  have hUC2 : ContDiffOn ℝ 2 G (Ioo 0 a) := hC2.mono (fun z hz => hz.1)
  set l : ℝ := x / 2 with hl'
  set u : ℝ := (x + a) / 2 with hu'
  have hl : 0 < l := by linarith
  have hxl : l < x := by linarith
  have hxu : x < u := by linarith
  have hu : u < a := by linarith
  have hlu : l < u := hxl.trans hxu
  have hRcontIcc : ContinuousOn (fun z => X.generator G z - q * G z) (Icc l u) :=
    avram_wave4_p3_generator_residual_continuousOn_compact_of_monotone_global_C2
      X q G hGnn hGmono hGc a l u hl hlu hu hUC2
  have hRcont : ContinuousOn R (Ioo l u) :=
    (hRcontIcc.mono (fun z hz => ⟨hz.1.le, hz.2.le⟩)).sub hp.continuousOn
  have haeLocal : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Ioo l u)), R z = 0 := by
    apply MeasureTheory.ae_restrict_of_ae_restrict_of_subset
      (show Ioo l u ⊆ Ioi (0 : ℝ) from fun z hz => hl.trans hz.1)
    exact haeR
  have hclosure : Ioo l u ⊆ closure (interior (Ioo l u)) := by
    simpa [isOpen_Ioo.interior_eq] using (subset_closure : Ioo l u ⊆ closure (Ioo l u))
  have hEqOn : EqOn R (fun _ : ℝ => (0 : ℝ)) (Ioo l u) :=
    MeasureTheory.Measure.eqOn_of_ae_eq haeLocal hRcont continuousOn_const hclosure
  have hRx := hEqOn ⟨hxl, hxu⟩
  simp only [hR] at hRx
  linarith

end VPClassical



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace VPClassical

open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma psi_split (X : SpectrallyNegativeLevy P 𝓕) (θ : ℝ) :
    X.ψ θ = X.c * θ + X.σ ^ 2 * θ ^ 2 / 2 +
      ∫ y in Iio (0 : ℝ), Real.exp (θ * y) - 1 -
        θ * (y * (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y) ∂X.ν := by
  simp only [SpectrallyNegativeLevy.ψ, laplaceExponent]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.one_def]
  ring

/-- Basic facts on the scale function and its primitives. -/
structure ScaleData (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (W : ℝ → ℝ) : Prop where
  mono : Monotone W
  zero : ∀ x < 0, W x = 0
  nn : ∀ x, 0 ≤ W x
  ii : ∀ a b, IntervalIntegrable W volume a b
  cont : ∀ x, 0 < x → ContinuousAt W x
  dU : ∀ x, 0 < x → deriv (prim W) x = W x
  Ucont : Continuous (prim W)
  Umono : Monotone (prim W)
  Unn : ∀ x, 0 ≤ prim W x
  Uzero : ∀ x < 0, prim W x = 0
  Uii : ∀ a b, IntervalIntegrable (prim W) volume a b
  dV : ∀ x, deriv (prim (prim W)) x = prim W x

lemma scaleData (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (W : ℝ → ℝ)
    (hW : IsScaleFunction X q W) : ScaleData X q W := by
  have mono : Monotone W := scaleFunction_monotone X q W hW
  have zero : ∀ x < 0, W x = 0 := hW.1
  have nn : ∀ x, 0 ≤ W x := fun x => by
    rcases lt_or_ge x 0 with h | h
    · rw [zero x h]
    · exact hW.2.1 x h
  have ii : ∀ a b, IntervalIntegrable W volume a b := fun a b => mono.intervalIntegrable
  have cont : ∀ x, 0 < x → ContinuousAt W x := fun x hx =>
    hW.2.2.1.continuousAt (Ici_mem_nhds hx)
  have dU : ∀ x, 0 < x → deriv (prim W) x = W x := fun x hx =>
    (prim_hasDerivAt W ii mono.measurable x (cont x hx)).deriv
  have Ucont := prim_continuous W ii
  have Umono := prim_monotone W ii nn
  have Uii : ∀ a b, IntervalIntegrable (prim W) volume a b := fun a b => Umono.intervalIntegrable
  exact ⟨mono, zero, nn, ii, cont, dU, Ucont, Umono, prim_nonneg W ii nn zero,
    fun x hx => prim_nonpos W zero x hx.le, Uii,
    fun x => (prim_hasDerivAt (prim W) Uii Ucont.measurable x Ucont.continuousAt).deriv⟩

lemma sigma_W0 (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ)
    (hW : IsScaleFunction X q W) : X.σ ^ 2 * W 0 = 0 := by
  rcases X.σ_nonneg.lt_or_eq with h | h
  · have hnbv : ¬ X.BoundedVariation := fun hbv => by rw [hbv.1] at h; exact lt_irrefl _ h
    rw [chat04_scale_zero_origin_of_unbounded_variation X hnbv q hq W hW, mul_zero]
  · rw [← h]; ring

/-- `(Γ - q) W̄ = 1` on `(0, ∞)`. -/
theorem U_resolvent (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hWd : ∀ x, 0 < x → DifferentiableAt ℝ W x) :
    ∀ x, 0 < x → X.generator (prim W) x - q * prim W x = 1 := by
  have D := scaleData X q W hW
  obtain ⟨β₀, hβ₀, hβ⟩ := psi_eventually_gt_of_standing X hX q hq
  apply residual_pointwise X q (prim W) (fun _ => 1) D.Unn D.Umono D.Ucont
    (avram_wave4_p2_scale_primitive_contDiffOn_two_of_standing X hX q hq W hW)
    continuous_const β₀
  intro θ hθ
  have hθ0 : 0 < θ := lt_of_le_of_lt hβ₀ hθ
  have hqθ : q < X.ψ θ := hβ θ hθ.le
  have hWlap := hW.2.2.2.2 θ hθ0.le hqθ
  have hder : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt W (deriv W x) x := fun x hx => (hWd x hx).hasDerivAt
  have hcont0 : ContinuousWithinAt W (Ici (0 : ℝ)) 0 := hW.2.2.1 0 (Set.mem_Ici.2 le_rfl)
  have hDint := chat07_scale_weighted_deriv_integrable_positive_halfline X q W hW θ hθ0.le hqθ
  have hDval := bv_scale_weighted_deriv_transform_of_boundary X q W hW θ hθ0.le hqθ hcont0 hder
    hWlap.1 hWlap.2
  have h2 : ∀ x, 0 < x → iteratedDeriv 2 (prim W) x = deriv W x := fun x hx =>
    avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv X q W hW x hx
  have hR := prim_residual_laplace X q W (deriv W) θ hθ0 D.zero D.nn D.mono hWlap.1 D.dU h2 hDint
  have hEint : IntegrableOn (fun x : ℝ => Real.exp (-(θ * x))) (Ioi (0 : ℝ)) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ0) 0
  have hEval : ∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) = 1 / θ := by
    simpa [neg_mul] using integral_exp_mul_Ioi (neg_neg_of_pos hθ0) (0 : ℝ)
  have heq : (fun x => Real.exp (-(θ * x)) * (X.generator (prim W) x - q * prim W x -
      (fun _ => (1:ℝ)) x)) = fun x => Real.exp (-(θ * x)) *
      (X.generator (prim W) x - q * prim W x) - Real.exp (-(θ * x)) := by
    funext x; ring
  rw [heq]
  refine ⟨hR.1.sub hEint, ?_⟩
  rw [integral_sub hR.1 hEint, hR.2, hEval, hDval, hWlap.2]
  have hσ := sigma_W0 X q hq W hW
  have hψ := psi_split X θ
  set J := ∫ y in Iio (0 : ℝ), Real.exp (θ * y) - 1 -
        θ * (y * (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y) ∂X.ν
  have hA : X.ψ θ - q ≠ 0 := ne_of_gt (sub_pos.mpr hqθ)
  have key : X.σ ^ 2 / 2 * (θ * (X.ψ θ - q)⁻¹ - W 0) + X.c * (X.ψ θ - q)⁻¹ +
      J * ((X.ψ θ - q)⁻¹ / θ) - q * ((X.ψ θ - q)⁻¹ / θ) =
      ((X.ψ θ - q)⁻¹ / θ) * (X.ψ θ - q) - X.σ ^ 2 * W 0 / 2 := by
    rw [hψ]; field_simp; ring
  rw [key, hσ]
  field_simp
  ring

/-- `(Γ - q) V = x` on `(0, ∞)` where `V = ∫_0^x W̄`. -/
theorem V_resolvent (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∀ x, 0 < x → X.generator (prim (prim W)) x - q * prim (prim W) x = x := by
  have D := scaleData X q W hW
  obtain ⟨β₀, hβ₀, hβ⟩ := psi_eventually_gt_of_standing X hX q hq
  -- C² of V
  have hUC1 : ContDiffOn ℝ 1 (prim W) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => ?_, by simp, ?_⟩
    · exact (prim_hasDerivAt W D.ii D.mono.measurable x (D.cont x hx)).differentiableAt
        |>.differentiableWithinAt
    · rw [contDiffOn_zero]
      have hWc : ContinuousOn W (Ioi 0) := fun x hx => (D.cont x hx).continuousWithinAt
      exact hWc.congr (fun x hx => D.dU x hx)
  have hVC2 : ContDiffOn ℝ 2 (prim (prim W)) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x _ => ?_, by simp, ?_⟩
    · exact (prim_hasDerivAt (prim W) D.Uii D.Ucont.measurable x D.Ucont.continuousAt)
        |>.differentiableAt.differentiableWithinAt
    · exact hUC1.congr (fun x _ => D.dV x)
  have hVc := prim_continuous (prim W) D.Uii
  have hVmono := prim_monotone (prim W) D.Uii D.Unn
  have hVnn := prim_nonneg (prim W) D.Uii D.Unn D.Uzero
  apply residual_pointwise X q (prim (prim W)) (fun x => x) hVnn hVmono hVc hVC2
    continuous_id β₀
  intro θ hθ
  have hθ0 : 0 < θ := lt_of_le_of_lt hβ₀ hθ
  have hqθ : q < X.ψ θ := hβ θ hθ.le
  have hWlap := hW.2.2.2.2 θ hθ0.le hqθ
  have hUlap := positive_laplace_interval_primitive_real W θ hθ0 hWlap.1
  have hUint : IntegrableOn (fun x => Real.exp (-(θ * x)) * prim W x) (Ioi 0) := hUlap.1
  have hUval : ∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * prim W x =
      (∫ x in Ioi (0:ℝ), Real.exp (-(θ * x)) * W x) / θ := hUlap.2
  have h2 : ∀ x, 0 < x → iteratedDeriv 2 (prim (prim W)) x = W x := by
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have : deriv (prim (prim W)) = prim W := funext D.dV
    rw [this]; exact D.dU x hx
  have hR := prim_residual_laplace X q (prim W) W θ hθ0 D.Uzero D.Unn D.Umono hUint
    (fun x _ => D.dV x) h2 hWlap.1
  -- Laplace transform of x
  have hEint : IntegrableOn (fun x : ℝ => Real.exp (-(θ * x)) * 1) (Ioi (0 : ℝ)) := by
    simpa only [neg_mul, mul_one] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ0) 0
  have hXlap := positive_laplace_interval_primitive_real (fun _ => (1:ℝ)) θ hθ0 hEint
  have hxeq : ∀ x : ℝ, (∫ s in (0:ℝ)..x, (fun _ => (1:ℝ)) s) = x := fun x => by simp
  simp only [hxeq] at hXlap
  have hEval : ∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) * 1 = 1 / θ := by
    simpa [neg_mul] using integral_exp_mul_Ioi (neg_neg_of_pos hθ0) (0 : ℝ)
  have heq : (fun x => Real.exp (-(θ * x)) * (X.generator (prim (prim W)) x -
      q * prim (prim W) x - (fun x => x) x)) = fun x => Real.exp (-(θ * x)) *
      (X.generator (prim (prim W)) x - q * prim (prim W) x) - Real.exp (-(θ * x)) * x := by
    funext x; ring
  rw [heq]
  refine ⟨hR.1.sub hXlap.1, ?_⟩
  rw [integral_sub hR.1 hXlap.1, hR.2, hXlap.2, hEval, hUval, hWlap.2]
  have hψ := psi_split X θ
  set J := ∫ y in Iio (0 : ℝ), Real.exp (θ * y) - 1 -
        θ * (y * (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y) ∂X.ν
  have hA : X.ψ θ - q ≠ 0 := ne_of_gt (sub_pos.mpr hqθ)
  have key : X.σ ^ 2 / 2 * (X.ψ θ - q)⁻¹ + X.c * ((X.ψ θ - q)⁻¹ / θ) +
      J * ((X.ψ θ - q)⁻¹ / θ / θ) - q * ((X.ψ θ - q)⁻¹ / θ / θ) =
      ((X.ψ θ - q)⁻¹ / θ / θ) * (X.ψ θ - q) := by
    rw [hψ]; field_simp; ring
  rw [key]
  field_simp
  ring

end VPClassical



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace VPClassical

open AvramDividend.Classical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma slope_exp_tendsto (x : ℝ) :
    Tendsto (fun θ : ℝ => θ⁻¹ * (Real.exp (θ * x) - 1)) (𝓝[>] 0) (𝓝 x) := by
  have h : HasDerivAt (fun θ : ℝ => Real.exp (θ * x)) x 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const x).exp
    simpa using this
  have := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono _ (fun θ (hθ : θ ∈ Ioi (0:ℝ)) => (ne_of_gt hθ : θ ≠ 0)))
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  simp [slope_def_field]
  ring

lemma Ici0_sdiff : Ici (0:ℝ) \ {0} = Ioi 0 := by
  ext x; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
  constructor
  · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
  · intro h; exact ⟨h.le, ne_of_gt h⟩

/-- Bound for the exponential slope. -/
lemma exp_slope_bound (θ x : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    |θ⁻¹ * (Real.exp (θ * x) - 1)| ≤ |x| + Real.exp (2 * x) := by
  have hθi : 0 < θ⁻¹ := inv_pos.2 hθ
  rcases le_or_gt x 0 with hx | hx
  · have h1 : Real.exp (θ * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 : 1 + θ * x ≤ Real.exp (θ * x) := by have := Real.add_one_le_exp (θ * x); linarith
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hθi.le (by linarith))]
    have : -(θ⁻¹ * (Real.exp (θ * x) - 1)) ≤ |x| := by
      rw [abs_of_nonpos hx]
      have : θ⁻¹ * (1 - Real.exp (θ * x)) ≤ θ⁻¹ * (-(θ * x)) :=
        mul_le_mul_of_nonneg_left (by linarith) hθi.le
      have e : θ⁻¹ * (-(θ * x)) = -x := by field_simp
      linarith
    linarith [Real.exp_pos (2 * x)]
  · have h1 : 1 ≤ Real.exp (θ * x) := Real.one_le_exp (by positivity)
    rw [abs_of_nonneg (mul_nonneg hθi.le (by linarith))]
    -- e^{u} - 1 ≤ u e^{u}
    have hu : Real.exp (θ * x) - 1 ≤ θ * x * Real.exp (θ * x) := by
      have := Real.add_one_le_exp (-(θ * x))
      have he : Real.exp (-(θ * x)) * Real.exp (θ * x) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (θ * x)]
    have hle : θ⁻¹ * (Real.exp (θ * x) - 1) ≤ x * Real.exp (θ * x) := by
      have := mul_le_mul_of_nonneg_left hu hθi.le
      have e : θ⁻¹ * (θ * x * Real.exp (θ * x)) = x * Real.exp (θ * x) := by field_simp
      linarith
    have hex : Real.exp (θ * x) ≤ Real.exp x := Real.exp_le_exp.2 (by nlinarith)
    have hxe : x ≤ Real.exp x := by have := Real.add_one_le_exp x; linarith
    have : x * Real.exp (θ * x) ≤ Real.exp (2 * x) := by
      rw [show 2 * x = x + x by ring, Real.exp_add]
      calc x * Real.exp (θ * x) ≤ x * Real.exp x := mul_le_mul_of_nonneg_left hex hx.le
        _ ≤ Real.exp x * Real.exp x := mul_le_mul_of_nonneg_right hxe (Real.exp_pos x).le
    linarith [abs_nonneg x]

/-- Right derivative of the moment generating function at `0`. -/
lemma mgf_hasDerivWithinAt (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) :
    HasDerivWithinAt (fun θ => ∫ ω, Real.exp (θ * X.X 1 ω) ∂P) (∫ ω, X.X 1 ω ∂P) (Ici 0) 0 := by
  haveI := X.isProbability
  have hint : Integrable (X.X 1) P := hX.2.1
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici0_sdiff]
  have hE : ∀ θ : ℝ, 0 ≤ θ → Integrable (fun ω => Real.exp (θ * X.X 1 ω)) P :=
    fun θ hθ => (X.laplace 1 θ hθ).1
  have hslope : ∀ θ ∈ Ioi (0:ℝ), slope (fun θ => ∫ ω, Real.exp (θ * X.X 1 ω) ∂P) 0 θ =
      ∫ ω, θ⁻¹ * (Real.exp (θ * X.X 1 ω) - 1) ∂P := by
    intro θ hθ
    rw [slope_def_field, integral_const_mul, integral_sub (hE θ (le_of_lt hθ))
      (integrable_const 1)]
    simp
    ring
  have hlim : Tendsto (fun θ => ∫ ω, θ⁻¹ * (Real.exp (θ * X.X 1 ω) - 1) ∂P) (𝓝[>] 0)
      (𝓝 (∫ ω, X.X 1 ω ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun ω => |X.X 1 ω| + Real.exp (2 * X.X 1 ω))
    · filter_upwards with θ
      exact ((by fun_prop : Continuous fun u : ℝ => θ⁻¹ * (Real.exp (θ * u) - 1)).comp_aestronglyMeasurable
        hint.aestronglyMeasurable)
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      exact exp_slope_bound θ _ hθ.1 hθ.2.le
    · exact hint.abs.add (hE 2 (by norm_num))
    · filter_upwards with ω
      exact slope_exp_tendsto (X.X 1 ω)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  exact (hslope θ hθ).symm

/-- Right derivative of `ψ` at `0`. -/
lemma psi_hasDerivWithinAt (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) :
    HasDerivWithinAt X.ψ (X.c + ∫ y in Iic (-1 : ℝ), y ∂X.ν) (Ici 0) 0 := by
  have hψ0 : X.ψ 0 = 0 := by rw [psi_split]; simp
  have hlarge := avram_ja18g_original_large_negative_signed_mark_integrable X hX
  set k : ℝ → ℝ → ℝ := fun θ y => Real.exp (θ * y) - 1 -
    θ * (y * (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y) with hk
  set ν := X.ν.restrict (Iio (0 : ℝ)) with hν
  have hminfull : Integrable (fun y : ℝ => min 1 (y ^ 2)) X.ν := by
    have hm : AEStronglyMeasurable (fun y : ℝ => min 1 (y ^ 2)) X.ν := by fun_prop
    have hnn' : 0 ≤ᵐ[X.ν] (fun y : ℝ => min 1 (y ^ 2)) := by
      filter_upwards with y; positivity
    exact (lintegral_ofReal_ne_top_iff_integrable hm hnn').mp (ne_of_lt X.ν_integrable)
  have hBint : Integrable (fun y : ℝ => min 1 (y ^ 2) + |(Iic (-1 : ℝ)).indicator (fun z => z) y|)
      ν := by
    refine (hminfull.mono_measure Measure.restrict_le_self).add ?_
    exact ((integrable_indicator_iff measurableSet_Iic).2 hlarge).abs.mono_measure
      Measure.restrict_le_self
  have hkm : ∀ θ : ℝ, Measurable (fun y => θ⁻¹ * k θ y) := by
    intro θ
    simp only [hk]
    have : Measurable (fun y : ℝ => (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y) :=
      measurable_const.indicator measurableSet_Ioo
    fun_prop
  have hneg : ∀ᵐ y ∂ν, y < 0 := by
    simpa only [hν, mem_Iio] using (ae_restrict_mem measurableSet_Iio :
      ∀ᵐ y : ℝ ∂(X.ν.restrict (Iio (0 : ℝ))), y ∈ Iio (0 : ℝ))
  have hlim : Tendsto (fun θ => ∫ y, θ⁻¹ * k θ y ∂ν) (𝓝[>] 0)
      (𝓝 (∫ y, (Iic (-1 : ℝ)).indicator (fun z => z) y ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ => min 1 (y ^ 2) + |(Iic (-1 : ℝ)).indicator (fun z => z) y|)
    · filter_upwards with θ; exact (hkm θ).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with θ hθ
      filter_upwards [hneg] with y hy
      rw [Real.norm_eq_abs]
      have hθ0 := hθ.1
      have hθi : 0 < θ⁻¹ := inv_pos.2 hθ0
      by_cases hsm : -1 < y
      · have hind : (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y = 1 :=
          indicator_of_mem (show y ∈ Ioo (-1:ℝ) 1 from ⟨hsm, by linarith⟩) _
        have hind2 : (Iic (-1 : ℝ)).indicator (fun z => z) y = 0 :=
          indicator_of_notMem (show y ∉ Iic (-1:ℝ) from fun h => by simp at h; linarith) _
        simp only [hk, hind, hind2, mul_one, abs_zero, add_zero]
        have hu : |θ * y| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith [hθ.2]
        have h1 := Real.abs_exp_sub_one_sub_id_le hu
        rw [abs_mul, abs_of_pos hθi]
        have hy2 : y ^ 2 ≤ 1 := by nlinarith
        rw [min_eq_right hy2]
        calc θ⁻¹ * |Real.exp (θ * y) - 1 - θ * y| ≤ θ⁻¹ * (θ * y) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 hθi.le
          _ = θ * y ^ 2 := by field_simp
          _ ≤ y ^ 2 := by nlinarith [hθ.2, sq_nonneg y]
      · push Not at hsm
        have hind : (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y = 0 :=
          indicator_of_notMem (show y ∉ Ioo (-1:ℝ) 1 from fun h => by linarith [h.1]) _
        have hind2 : (Iic (-1 : ℝ)).indicator (fun z => z) y = y :=
          indicator_of_mem (show y ∈ Iic (-1:ℝ) from hsm) _
        simp only [hk, hind, hind2, mul_zero, sub_zero]
        have := exp_slope_bound θ y hθ0 hθ.2.le
        have h1 : Real.exp (θ * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have h2 : 1 + θ * y ≤ Real.exp (θ * y) := by have := Real.add_one_le_exp (θ * y); linarith
        rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hθi.le (by linarith))]
        have : θ⁻¹ * (1 - Real.exp (θ * y)) ≤ θ⁻¹ * (-(θ * y)) :=
          mul_le_mul_of_nonneg_left (by linarith) hθi.le
        have e : θ⁻¹ * (-(θ * y)) = -y := by field_simp
        have hm : 0 ≤ min 1 (y ^ 2) := by positivity
        rw [abs_of_neg (by linarith : y < 0)]
        linarith
    · exact hBint
    · filter_upwards [hneg] with y hy
      by_cases hsm : -1 < y
      · have hind : (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y = 1 :=
          indicator_of_mem (show y ∈ Ioo (-1:ℝ) 1 from ⟨hsm, by linarith⟩) _
        have hind2 : (Iic (-1 : ℝ)).indicator (fun z => z) y = 0 :=
          indicator_of_notMem (show y ∉ Iic (-1:ℝ) from fun h => by simp at h; linarith) _
        simp only [hk, hind, hind2, mul_one]
        have := slope_exp_tendsto y
        have h2 : Tendsto (fun θ : ℝ => θ⁻¹ * (Real.exp (θ * y) - 1) - y) (𝓝[>] 0) (𝓝 (y - y)) :=
          this.sub tendsto_const_nhds
        rw [sub_self] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with θ hθ
        have : θ ≠ 0 := ne_of_gt hθ
        field_simp
      · push Not at hsm
        have hind : (Ioo (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) y = 0 :=
          indicator_of_notMem (show y ∉ Ioo (-1:ℝ) 1 from fun h => by linarith [h.1]) _
        have hind2 : (Iic (-1 : ℝ)).indicator (fun z => z) y = y :=
          indicator_of_mem (show y ∈ Iic (-1:ℝ) from hsm) _
        simp only [hk, hind, hind2, mul_zero, sub_zero]
        exact slope_exp_tendsto y
  have hval : (∫ y, (Iic (-1 : ℝ)).indicator (fun z => z) y ∂ν) = ∫ y in Iic (-1 : ℝ), y ∂X.ν := by
    rw [hν, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext y; simp only [mem_inter_iff, mem_Iic, mem_Iio]; constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, by linarith⟩
  rw [hval] at hlim
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici0_sdiff]
  have hσ : Tendsto (fun θ : ℝ => X.c + X.σ ^ 2 * θ / 2 + ∫ y, θ⁻¹ * k θ y ∂ν) (𝓝[>] 0)
      (𝓝 (X.c + X.σ ^ 2 * 0 / 2 + ∫ y in Iic (-1 : ℝ), y ∂X.ν)) := by
    apply Tendsto.add _ hlim
    apply Tendsto.add tendsto_const_nhds
    apply Tendsto.div_const
    exact (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
  simp only [mul_zero, zero_div, add_zero] at hσ
  refine hσ.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  rw [slope_def_field, hψ0, psi_split, integral_const_mul]
  simp only [hk, sub_zero]
  field_simp
  ring

/-- The mean of `X_1`: `E[X_1] = c + ∫_{(-∞,-1]} y ν(dy)`. -/
theorem mean_formula (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) :
    ∫ ω, X.X 1 ω ∂P = X.c + ∫ y in Iic (-1 : ℝ), y ∂X.ν := by
  have h1 := mgf_hasDerivWithinAt X hX
  have h2 := psi_hasDerivWithinAt X hX
  have hψ0 : X.ψ 0 = 0 := by rw [psi_split]; simp
  have h3 : HasDerivWithinAt (fun θ => Real.exp (X.ψ θ))
      (Real.exp (X.ψ 0) * (X.c + ∫ y in Iic (-1 : ℝ), y ∂X.ν)) (Ici 0) 0 :=
    (Real.hasDerivAt_exp (X.ψ 0)).comp_hasDerivWithinAt 0 h2
  rw [hψ0, Real.exp_zero, one_mul] at h3
  have h4 : HasDerivWithinAt (fun θ => ∫ ω, Real.exp (θ * X.X 1 ω) ∂P)
      (X.c + ∫ y in Iic (-1 : ℝ), y ∂X.ν) (Ici 0) 0 := by
    refine h3.congr (fun θ hθ => ?_) ?_
    · have := (X.laplace 1 θ hθ).2
      simp only [NNReal.coe_one, one_mul] at this
      exact this
    · have := (X.laplace 1 0 le_rfl).2
      simp only [NNReal.coe_one, one_mul] at this
      exact this
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1 h4

end VPClassical



open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.VPH

open AvramDividend.BailOut VPClassical

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma Zq_eq (q : ℝ) (W : ℝ → ℝ) : Zq q W = fun z => 1 + q * prim W z := rfl

lemma Zbar_eq (q : ℝ) (W : ℝ → ℝ) (hii : ∀ a b, IntervalIntegrable (prim W) volume a b) :
    Zbar q W = fun z => z + q * prim (prim W) z := by
  funext z
  unfold Zbar
  rw [Zq_eq]
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hii 0 z).const_mul q),
    intervalIntegral.integral_const_mul]
  simp [prim]

/-- `V = ∫ W̄` is `C²` on `(0,∞)`. -/
lemma V_contDiffOn (W : ℝ → ℝ) (D_ii : ∀ a b, IntervalIntegrable W volume a b)
    (hWm : Measurable W) (hWc : ∀ x, 0 < x → ContinuousAt W x)
    (hUc : Continuous (prim W)) (hUii : ∀ a b, IntervalIntegrable (prim W) volume a b) :
    ContDiffOn ℝ 2 (prim (prim W)) (Ioi 0) := by
  have dU : ∀ x, 0 < x → deriv (prim W) x = W x := fun x hx =>
    (prim_hasDerivAt W D_ii hWm x (hWc x hx)).deriv
  have dV : ∀ x, deriv (prim (prim W)) x = prim W x := fun x =>
    (prim_hasDerivAt (prim W) hUii hUc.measurable x hUc.continuousAt).deriv
  have hUC1 : ContDiffOn ℝ 1 (prim W) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => ?_, by simp, ?_⟩
    · exact (prim_hasDerivAt W D_ii hWm x (hWc x hx)).differentiableAt.differentiableWithinAt
    · rw [contDiffOn_zero]
      have hWc' : ContinuousOn W (Ioi 0) := fun x hx => (hWc x hx).continuousWithinAt
      exact hWc'.congr (fun x hx => dU x hx)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x _ => ?_, by simp, ?_⟩
  · exact (prim_hasDerivAt (prim W) hUii hUc.measurable x hUc.continuousAt)
      |>.differentiableAt.differentiableWithinAt
  · exact hUC1.congr (fun x _ => dV x)

/-- Core of `VP_Zq_harmonic`. -/
theorem Zq_harm_core [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions) {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ}
    (hW : Lv.triplet.IsScaleFunction q W) (hd : ∀ x, 0 < x → 0 < deriv W x)
    (x : ℝ) (hx : 0 < x) :
    Integrable (fun y => Zq q W (x + y) - Zq q W x -
        (if |y| < 1 then deriv (Zq q W) x * y else 0)) Lv.triplet.ν ∧
      generator Lv.triplet (Zq q W) x - q * Zq q W x = 0 := by
  obtain ⟨L, hc, hσ, hν, -, hψ, -, -, hstand, hmean, hgen, -, hscale⟩ :=
    AvramDividend.BailOut.classical_bridge Lv
  have hX := hstand hL
  have hWc := hscale q W hq.le hW
  have D := scaleData L q W hWc
  have hWd : ∀ x, 0 < x → DifferentiableAt ℝ W x := fun x hx =>
    differentiableAt_of_deriv_ne_zero (hd x hx).ne'
  have hres := U_resolvent L hX q hq W hWc hWd x hx
  rw [hgen] at hres
  have hUC2 : ContDiffOn ℝ 2 (prim W) (Ioi 0) :=
    AvramDividend.Classical.avram_wave4_p2_scale_primitive_contDiffOn_two_of_standing L hX q hq W hWc
  have hUint := AvramDividend.BailOut.VPAux.integrand_integrable Lv.triplet (prim W) D.Ucont x hx
    hUC2 (prim W x) (fun z hz => by
      rw [abs_of_nonneg (D.Unn z)]; exact D.Umono hz)
  have hdZ : deriv (Zq q W) x = q * deriv (prim W) x := by
    rw [Zq_eq]
    have := ((prim_hasDerivAt W D.ii D.mono.measurable x (D.cont x hx)).const_mul q).const_add 1
    rw [this.deriv, D.dU x hx]
  have hfun : (fun y => Zq q W (x + y) - Zq q W x -
      (if |y| < 1 then deriv (Zq q W) x * y else 0)) = fun y => q * (prim W (x + y) - prim W x -
      (if |y| < 1 then deriv (prim W) x * y else 0)) := by
    funext y; rw [hdZ, Zq_eq]; split_ifs <;> ring
  refine ⟨by rw [hfun]; exact hUint.const_mul q, ?_⟩
  -- generator of Zq
  have h2 : iteratedDeriv 2 (Zq q W) x = q * iteratedDeriv 2 (prim W) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, Zq_eq]
    have : deriv (fun z => 1 + q * prim W z) = fun z => q * deriv (prim W) z := by
      funext z; rw [deriv_const_add, deriv_const_mul_field']
    rw [this, deriv_const_mul_field']
  have hd1 : deriv (Zq q W) x = q * deriv (prim W) x := hdZ
  unfold generator at hres ⊢
  rw [h2, hfun, hd1, integral_const_mul]
  rw [Zq_eq]
  linear_combination q * hres

/-- Core of `VP_Zbar_harmonic`. -/
theorem Zbar_harm_core [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕)
    (hL : Lv.StandingAssumptions) {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ}
    (hW : Lv.triplet.IsScaleFunction q W)
    (x : ℝ) (hx : 0 < x) :
    Integrable (fun y => Zbar q W (x + y) - Zbar q W x -
        (if |y| < 1 then deriv (Zbar q W) x * y else 0)) Lv.triplet.ν ∧
      generator Lv.triplet (Zbar q W) x - q * (Zbar q W x + Lv.psiDerivZero / q) = 0 := by
  obtain ⟨L, hc, hσ, hν, -, hψ, -, -, hstand, hmean, hgen, -, hscale⟩ :=
    AvramDividend.BailOut.classical_bridge Lv
  have hX := hstand hL
  have hWc := hscale q W hq.le hW
  have D := scaleData L q W hWc
  have hres := V_resolvent L hX q hq W hWc x hx
  rw [hgen] at hres
  have hmf := mean_formula L hX
  rw [hmean] at hmf
  have hlarge := AvramDividend.Classical.avram_ja18g_original_large_negative_signed_mark_integrable
    L hX
  rw [hν] at hlarge hmf
  set V := prim (prim W) with hV
  have hVc : Continuous V := prim_continuous (prim W) D.Uii
  have hVmono : Monotone V := prim_monotone (prim W) D.Uii D.Unn
  have hVnn : ∀ z, 0 ≤ V z := prim_nonneg (prim W) D.Uii D.Unn D.Uzero
  have hVC2 : ContDiffOn ℝ 2 V (Ioi 0) :=
    V_contDiffOn W D.ii D.mono.measurable D.cont D.Ucont D.Uii
  have hVint := AvramDividend.BailOut.VPAux.integrand_integrable Lv.triplet V hVc x hx
    hVC2 (V x) (fun z hz => by rw [abs_of_nonneg (hVnn z)]; exact hVmono hz)
  have hVd : ∀ z, HasDerivAt V (prim W z) z := fun z =>
    prim_hasDerivAt (prim W) D.Uii D.Ucont.measurable z D.Ucont.continuousAt
  have hZb := Zbar_eq q W D.Uii
  have hdZ : deriv (Zbar q W) x = 1 + q * deriv V x := by
    rw [hZb]
    have : HasDerivAt (fun z => z + q * V z) (1 + q * prim W x) x :=
      (hasDerivAt_id' x).add ((hVd x).const_mul q)
    rw [this.deriv, (hVd x).deriv]
  -- linear part
  set lin : ℝ → ℝ := fun y => y - (if |y| < 1 then 1 * y else 0) with hlin
  have hlin_ae : lin =ᵐ[Lv.triplet.ν] (Iic (-1 : ℝ)).indicator (fun z => z) := by
    filter_upwards [AvramDividend.BailOut.VPAux.ae_neg Lv.triplet] with y hy
    simp only [hlin]
    by_cases h : -1 < y
    · rw [if_pos (by rw [abs_lt]; constructor <;> linarith),
        indicator_of_notMem (show y ∉ Iic (-1:ℝ) from fun h' => by simp at h'; linarith)]
      ring
    · push Not at h
      rw [if_neg (by rw [abs_lt]; intro h'; linarith [h'.1]), indicator_of_mem (show y ∈ Iic (-1:ℝ) from h)]
      ring
  have hlinI : Integrable lin Lv.triplet.ν :=
    ((integrable_indicator_iff measurableSet_Iic).2 hlarge).congr hlin_ae.symm
  have hlinval : ∫ y, lin y ∂Lv.triplet.ν = ∫ y in Iic (-1 : ℝ), y ∂Lv.triplet.ν := by
    rw [integral_congr_ae hlin_ae, integral_indicator measurableSet_Iic]
  have hfun : (fun y => Zbar q W (x + y) - Zbar q W x -
      (if |y| < 1 then deriv (Zbar q W) x * y else 0)) = fun y => lin y + q * (V (x + y) - V x -
      (if |y| < 1 then deriv V x * y else 0)) := by
    funext y; rw [hdZ, hZb]; simp only [hlin]; split_ifs <;> ring
  have hVintq := hVint.const_mul q
  refine ⟨by rw [hfun]; exact hlinI.add hVintq, ?_⟩
  have h2 : iteratedDeriv 2 (Zbar q W) x = q * iteratedDeriv 2 V x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hZb]
    have : deriv (fun z => z + q * V z) = fun z => 1 + q * deriv V z := by
      funext z
      have : HasDerivAt (fun z => z + q * V z) (1 + q * prim W z) z :=
        (hasDerivAt_id' z).add ((hVd z).const_mul q)
      rw [this.deriv, (hVd z).deriv]
    rw [this]
    have : deriv (fun z => 1 + q * deriv V z) = fun z => q * deriv (deriv V) z := by
      funext z; rw [deriv_const_add, deriv_const_mul_field']
    rw [this]
  unfold generator at hres ⊢
  rw [h2, hfun, hdZ, integral_add hlinI hVintq, integral_const_mul, hlinval]
  have hZbx : Zbar q W x = x + q * V x := by rw [hZb]
  rw [hZbx, hmf, hc]
  have hq0 : q ≠ 0 := hq.ne'
  have e : q * ((Lv.triplet.c + ∫ y in Iic (-1:ℝ), y ∂Lv.triplet.ν) / q) =
      Lv.triplet.c + ∫ y in Iic (-1:ℝ), y ∂Lv.triplet.ν := by field_simp
  rw [mul_add, mul_add, e]
  linear_combination q * hres

end AvramDividend.BailOut.VPH



open MeasureTheory
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (x : ℝ) (hx : 0 < x) :
    Integrable (fun y => AvramDividend.BailOut.Zq q W (x + y) - AvramDividend.BailOut.Zq q W x -
        (if |y| < 1 then deriv (AvramDividend.BailOut.Zq q W) x * y else 0)) Lv.triplet.ν ∧
      AvramDividend.BailOut.generator Lv.triplet (AvramDividend.BailOut.Zq q W) x - q * AvramDividend.BailOut.Zq q W x = 0 := by
  obtain ⟨-, hd, -⟩ := AvramDividend.BailOut.scale_basic_facts Lv hL hq hW
  exact AvramDividend.BailOut.VPH.Zq_harm_core Lv hL hq hW hd x hx

