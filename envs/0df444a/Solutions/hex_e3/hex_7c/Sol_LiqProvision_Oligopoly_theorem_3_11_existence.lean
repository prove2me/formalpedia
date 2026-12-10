-- Prove2me | solution 1 for LiqProvision.Oligopoly.theorem_3_11_existence
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:11:19.635189+00:00
-- url     : https://prove2.me/submissions/1f0c4a7f-5b44-4036-b13e-0f44826b8e02

import Mathlib
import Definitions.hex_8b.hex_27.Def_LiqProvision_Oligopoly_Model

open Filter MeasureTheory Set Matrix
open scoped Topology ContDiff ENNReal

namespace LiqProvThm311ExCore
open LiqProvision.Oligopoly


/-! ### 1. Positive Log-Concave Probability Densities on `ℝ` -/

private structure PosLogConcavePDF (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < f x
  integrable : Integrable f volume
  integral_eq_one : ∫ x, f x = 1
  concave_log : ConcaveOn ℝ univ (fun x => Real.log (f x))

private lemma PosLogConcavePDF.of_standing {f : ℝ → ℝ} (hd : IsDensity f) (hlc : LogConcave f) :
    PosLogConcavePDF f :=
  ⟨hd.1, hd.2.1, hd.2.2, hlc⟩

private lemma PosLogConcavePDF.nonneg {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) : 0 ≤ f x :=
  (hf.pos x).le

private lemma PosLogConcavePDF.continuous {f : ℝ → ℝ} (hf : PosLogConcavePDF f) : Continuous f := by
  have hlog_c : Continuous (fun x => Real.log (f x)) := by
    rw [← continuousOn_univ]
    have h := hf.concave_log.continuousOn_interior
    simpa [interior_univ] using h
  have heq : f = fun x => Real.exp (Real.log (f x)) := funext fun x => (Real.exp_log (hf.pos x)).symm
  rw [heq]; exact Real.continuous_exp.comp hlog_c

private lemma PosLogConcavePDF.measurable {f : ℝ → ℝ} (hf : PosLogConcavePDF f) : Measurable f :=
  hf.continuous.measurable

private lemma PosLogConcavePDF.exists_exp_decay_abs {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ C > 0, ∃ r > 0, ∀ x : ℝ, f x ≤ C * Real.exp (-r * |x|) := by
  -- Find `b > 0` with `f b < f 0`
  have hb_ex : ∃ b > (0 : ℝ), f b < f 0 := by
    by_contra h; push Not at h
    let R : ℝ := 2 / f 0
    have hR : 0 < R := div_pos two_pos (hf.pos 0)
    have h1 : R * f 0 ≤ ∫ x in Ioc (0 : ℝ) R, f x := by
      have hc : ∫ _ in Ioc (0 : ℝ) R, f 0 = R * f 0 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hR.le]
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hf.integrable.integrableOn measurableSet_Ioc fun x hx => h x hx.1
    have h2 : ∫ x in Ioc (0 : ℝ) R, f x ≤ ∫ x, f x :=
      setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    have hRf : R * f 0 = 2 := div_mul_cancel₀ 2 (hf.pos 0).ne'
    linarith [hf.integral_eq_one]
  -- Find `a < 0` with `f a < f 0`
  have ha_ex : ∃ a < (0 : ℝ), f a < f 0 := by
    by_contra h; push Not at h
    let R : ℝ := 2 / f 0
    have hR : 0 < R := div_pos two_pos (hf.pos 0)
    have h1 : R * f 0 ≤ ∫ x in Ioc (-R) (0 : ℝ), f x := by
      have hc : ∫ _ in Ioc (-R) (0 : ℝ), f 0 = R * f 0 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_neg_eq_add, zero_add,
            ENNReal.toReal_ofReal hR.le]
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hf.integrable.integrableOn measurableSet_Ioc fun x hx => by
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · exact le_rfl
          · exact h x hlt
    have h2 : ∫ x in Ioc (-R) (0 : ℝ), f x ≤ ∫ x, f x :=
      setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    have hRf : R * f 0 = 2 := div_mul_cancel₀ 2 (hf.pos 0).ne'
    linarith [hf.integral_eq_one]
  obtain ⟨b, hb_pos, hfb⟩ := hb_ex
  obtain ⟨a, ha_neg, hfa⟩ := ha_ex
  let r₁ : ℝ := (Real.log (f 0) - Real.log (f b)) / b
  have hr₁ : 0 < r₁ := div_pos (sub_pos.mpr (Real.log_lt_log (hf.pos b) hfb)) hb_pos
  have hright : ∀ x ≥ b, f x ≤ f 0 * Real.exp (-r₁ * x) := fun x hx => by
    have hx_pos : 0 < x := hb_pos.trans_le hx
    have hθ_nn : 0 ≤ b / x := div_nonneg hb_pos.le hx_pos.le
    have h1θ_nn : 0 ≤ 1 - b / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr hx)
    have hcomb : (1 - b / x) • (0 : ℝ) + (b / x) • x = b := by
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hx_pos.ne']
    have hconc := hf.concave_log.2 (mem_univ (0 : ℝ)) (mem_univ x) h1θ_nn hθ_nn (sub_add_cancel _ _)
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    have hlog_le : Real.log (f x) ≤ Real.log (f 0) - r₁ * x := by
      have hmul : b / x * Real.log (f x) ≤ Real.log (f b) - (1 - b / x) * Real.log (f 0) := by linarith
      have h1 : Real.log (f x) ≤ (x / b) * (Real.log (f b) - (1 - b / x) * Real.log (f 0)) := by
        have hxb : 0 < x / b := div_pos hx_pos hb_pos
        have := mul_le_mul_of_nonneg_left hmul hxb.le
        rwa [← mul_assoc, show (x / b) * (b / x) = 1 by field_simp [hb_pos.ne', hx_pos.ne'], one_mul] at this
      have h2 : (x / b) * (Real.log (f b) - (1 - b / x) * Real.log (f 0)) = Real.log (f 0) - r₁ * x := by
        dsimp only [r₁]; field_simp [hb_pos.ne', hx_pos.ne']; ring
      linarith
    calc f x = Real.exp (Real.log (f x)) := (Real.exp_log (hf.pos x)).symm
      _ ≤ Real.exp (Real.log (f 0) - r₁ * x) := Real.exp_le_exp.mpr hlog_le
      _ = f 0 * Real.exp (-r₁ * x) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (hf.pos 0), neg_mul]
  let r₂ : ℝ := (Real.log (f 0) - Real.log (f a)) / (-a)
  have hr₂ : 0 < r₂ := div_pos (sub_pos.mpr (Real.log_lt_log (hf.pos a) hfa)) (neg_pos.mpr ha_neg)
  have hleft : ∀ x ≤ a, f x ≤ f 0 * Real.exp (r₂ * x) := fun x hx => by
    have hx_neg : x < 0 := hx.trans_lt ha_neg
    have hθ_nn : 0 ≤ a / x := div_nonneg_of_nonpos ha_neg.le hx_neg.le
    have h1θ_nn : 0 ≤ 1 - a / x := sub_nonneg.mpr ((div_le_one_of_neg hx_neg).mpr hx)
    have hcomb : (1 - a / x) • (0 : ℝ) + (a / x) • x = a := by
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hx_neg.ne]
    have hconc := hf.concave_log.2 (mem_univ (0 : ℝ)) (mem_univ x) h1θ_nn hθ_nn (sub_add_cancel _ _)
    rw [hcomb] at hconc
    simp only [smul_eq_mul] at hconc
    have hlog_le : Real.log (f x) ≤ Real.log (f 0) + r₂ * x := by
      have hmul : a / x * Real.log (f x) ≤ Real.log (f a) - (1 - a / x) * Real.log (f 0) := by linarith
      have hxa : 0 < x / a := div_pos_of_neg_of_neg hx_neg ha_neg
      have h1 : Real.log (f x) ≤ (x / a) * (Real.log (f a) - (1 - a / x) * Real.log (f 0)) := by
        have := mul_le_mul_of_nonneg_left hmul hxa.le
        rwa [← mul_assoc, show (x / a) * (a / x) = 1 by field_simp [ha_neg.ne, hx_neg.ne], one_mul] at this
      have h2 : (x / a) * (Real.log (f a) - (1 - a / x) * Real.log (f 0)) = Real.log (f 0) + r₂ * x := by
        dsimp only [r₂]; field_simp [ha_neg.ne, hx_neg.ne]; ring
      linarith
    calc f x = Real.exp (Real.log (f x)) := (Real.exp_log (hf.pos x)).symm
      _ ≤ Real.exp (Real.log (f 0) + r₂ * x) := Real.exp_le_exp.mpr hlog_le
      _ = f 0 * Real.exp (r₂ * x) := by rw [Real.exp_add, Real.exp_log (hf.pos 0)]
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨M₀, _, hM₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (ha_neg.le.trans hb_pos.le))
    hf.continuous.continuousOn
  let C : ℝ := max (f 0) (f M₀ * Real.exp (r * max (-a) b))
  have hC : 0 < C := (hf.pos 0).trans_le (le_max_left _ _)
  refine ⟨C, hC, r, hr, fun x => ?_⟩
  rcases le_or_gt x a with hxa | hax
  · have h1 := hleft x hxa
    have h2 : r₂ * x ≤ -r * |x| := by
      rw [abs_of_neg (hxa.trans_lt ha_neg), mul_neg, neg_mul]
      have : r ≤ r₂ := min_le_right _ _
      nlinarith [hxa.trans_lt ha_neg]
    exact h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC.le)
  · rcases le_or_gt b x with hbx | hxb
    · have h1 := hright x hbx
      have h2 : -r₁ * x ≤ -r * |x| := by
        rw [abs_of_pos (hb_pos.trans_le hbx)]
        have : r ≤ r₁ := min_le_left _ _
        nlinarith [hb_pos.trans_le hbx]
      exact h1.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hC.le)
    · have hxm : f x ≤ f M₀ := hM₀ ⟨hax.le, hxb.le⟩
      have habs : |x| ≤ max (-a) b := by
        rw [abs_le]; exact ⟨by linarith [le_max_left (-a) b], by linarith [le_max_right (-a) b]⟩
      have hmul : f M₀ ≤ f M₀ * Real.exp (r * max (-a) b) * Real.exp (-r * |x|) := by
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right (hf.nonneg M₀) (Real.one_le_exp (by nlinarith))
      exact (hxm.trans hmul).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma PosLogConcavePDF.bddAbove {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ M > 0, ∀ x, f x ≤ M := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine ⟨C, hC, fun x => (hdec x).trans ?_⟩
  exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x]))

private lemma PosLogConcavePDF.tendsto_zero_atTop {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine squeeze_zero' (Eventually.of_forall hf.nonneg)
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx => by
      simpa [abs_of_nonneg hx] using hdec x) ?_
  simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).const_mul C

private lemma PosLogConcavePDF.tendsto_zero_atBot {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine squeeze_zero' (Eventually.of_forall hf.nonneg)
    ((eventually_le_atBot (0 : ℝ)).mono fun x hx => by
      simpa [abs_of_nonpos hx, mul_neg, neg_mul] using hdec x) ?_
  simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot hr tendsto_id)).const_mul C

private lemma pow_abs_mul_exp_neg_le {r : ℝ} (hr : 0 < r) (p : ℕ) (x : ℝ) :
    |x| ^ p * Real.exp (-r * |x|) ≤
      ((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (-(r / 2) * |x|) := by
  have hr2 : 0 < r / 2 := half_pos hr
  have h1 : (r / 2 * |x|) ^ p / (p.factorial : ℝ) ≤ Real.exp (r / 2 * |x|) :=
    Real.pow_div_factorial_le_exp _ (mul_nonneg hr2.le (abs_nonneg x)) p
  have hfac : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr (Nat.factorial_pos p)
  have h2 : |x| ^ p ≤ ((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (r / 2 * |x|) := by
    rw [mul_pow, div_le_iff₀ hfac] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr2 p)]
    linarith
  calc |x| ^ p * Real.exp (-r * |x|)
      ≤ (((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (r / 2 * |x|)) * Real.exp (-r * |x|) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (-(r / 2) * |x|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Iic (0 : ℝ)) volume := by
      have h := integrableOn_exp_mul_Iic ha (0 : ℝ)
      exact h
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  · have h2 : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi (0 : ℝ)) volume :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) (0 : ℝ)
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]

private lemma PosLogConcavePDF.integrable_pow_mul {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (p : ℕ) :
    Integrable (fun x : ℝ => x ^ p * f x) volume := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  have hdom : Integrable (fun x : ℝ => (C * ((p.factorial : ℝ) / (r / 2) ^ p)) * Real.exp (-(r / 2) * |x|)) volume :=
    (integrable_exp_neg_abs (half_pos hr)).const_mul _
  refine hdom.mono' ((continuous_pow p).mul hf.continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (hf.pos x)]
  calc |x| ^ p * f x ≤ |x| ^ p * (C * Real.exp (-r * |x|)) :=
        mul_le_mul_of_nonneg_left (hdec x) (pow_nonneg (abs_nonneg x) p)
    _ = C * (|x| ^ p * Real.exp (-r * |x|)) := by ring
    _ ≤ C * (((p.factorial : ℝ) / (r / 2) ^ p) * Real.exp (-(r / 2) * |x|)) :=
        mul_le_mul_of_nonneg_left (pow_abs_mul_exp_neg_le hr p x) hC.le
    _ = (C * ((p.factorial : ℝ) / (r / 2) ^ p)) * Real.exp (-(r / 2) * |x|) := by ring

private lemma PosLogConcavePDF.bddAbove_abs_mul {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ M > 0, ∀ x : ℝ, |x * f x| ≤ M := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  let M : ℝ := C * (1 / (r / 2))
  have hM : 0 < M := mul_pos hC (div_pos one_pos (half_pos hr))
  refine ⟨M, hM, fun x => ?_⟩
  rw [abs_mul, abs_of_pos (hf.pos x)]
  have h1 := pow_abs_mul_exp_neg_le hr 1 x
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1
  calc |x| * f x ≤ |x| * (C * Real.exp (-r * |x|)) :=
        mul_le_mul_of_nonneg_left (hdec x) (abs_nonneg x)
    _ = C * (|x| * Real.exp (-r * |x|)) := by ring
    _ ≤ C * ((1 / (r / 2)) * Real.exp (-(r / 2) * |x|)) := mul_le_mul_of_nonneg_left h1 hC.le
    _ ≤ C * ((1 / (r / 2)) * 1) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC.le
        exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
    _ = M := by dsimp only [M]; ring

private lemma PosLogConcavePDF.cdf_le_exp_decay {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ C > 0, ∃ r > 0, ∀ x : ℝ, ∫ y in Iic x, f y ≤ C * Real.exp (r * x) := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine ⟨max (C / r) 1, zero_lt_one.trans_le (le_max_right _ _), r, hr, fun x => ?_⟩
  rcases le_or_gt x 0 with hx | hx
  · have h1 : ∫ y in Iic x, f y ≤ ∫ y in Iic x, C * Real.exp (r * y) := by
      refine setIntegral_mono_on hf.integrable.integrableOn ((integrableOn_exp_mul_Iic hr x).const_mul C)
        measurableSet_Iic fun y hy => ?_
      have hyn : y ≤ 0 := hy.trans hx
      simpa [abs_of_nonpos hyn, mul_neg, neg_mul] using hdec y
    have h2 : ∫ y in Iic x, C * Real.exp (r * y) = (C / r) * Real.exp (r * x) := by
      rw [integral_const_mul, integral_exp_mul_Iic hr x]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 : ∫ y in Iic x, f y ≤ 1 := by
      rw [← hf.integral_eq_one]
      exact setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    have h2 : 1 ≤ Real.exp (r * x) := Real.one_le_exp (by positivity)
    calc ∫ y in Iic x, f y ≤ 1 * Real.exp (r * x) := by linarith
      _ ≤ max (C / r) 1 * Real.exp (r * x) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma PosLogConcavePDF.survival_le_exp_decay {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ C > 0, ∃ r > 0, ∀ x : ℝ, ∫ y in Ioi x, f y ≤ C * Real.exp (-r * x) := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hf.exists_exp_decay_abs
  refine ⟨max (C / r) 1, zero_lt_one.trans_le (le_max_right _ _), r, hr, fun x => ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · have h1 : ∫ y in Ioi x, f y ≤ ∫ y in Ioi x, C * Real.exp (-r * y) := by
      refine setIntegral_mono_on hf.integrable.integrableOn
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) x).const_mul C)
        measurableSet_Ioi fun y hy => ?_
      have hyp : 0 ≤ y := hx.trans hy.le
      simpa [abs_of_nonneg hyp] using hdec y
    have h2 : ∫ y in Ioi x, C * Real.exp (-r * y) = (C / r) * Real.exp (-r * x) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) x]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h1 : ∫ y in Ioi x, f y ≤ 1 := by
      rw [← hf.integral_eq_one]
      exact setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
    have h2 : 1 ≤ Real.exp (-r * x) := Real.one_le_exp (by nlinarith)
    calc ∫ y in Ioi x, f y ≤ 1 * Real.exp (-r * x) := by linarith
      _ ≤ max (C / r) 1 * Real.exp (-r * x) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma PosLogConcavePDF.cdf_add_survival_eq_one {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    (∫ y in Iic x, f y) + (∫ y in Ioi x, f y) = 1 := by
  rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf.integrable.integrableOn hf.integrable.integrableOn,
      Iic_union_Ioi, setIntegral_univ, hf.integral_eq_one]

private lemma PosLogConcavePDF.cdf_pos {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    0 < ∫ y in Iic x, f y := by
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (sub_one_lt x).le) hf.continuous.continuousOn
  have h1 : f m ≤ ∫ y in Ioc (x - 1) x, f y := by
    have hc : ∫ _ in Ioc (x - 1) x, f m = f m := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_sub_cancel,
          ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf.integrable.integrableOn measurableSet_Ioc fun y hy => hm (Ioc_subset_Icc_self hy)
  exact (hf.pos m).trans_le (h1.trans (setIntegral_mono_set hf.integrable.integrableOn
    (ae_of_all _ hf.nonneg) (Eventually.of_forall Ioc_subset_Iic_self)))

private lemma PosLogConcavePDF.survival_pos {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    0 < ∫ y in Ioi x, f y := by
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (lt_add_one x).le) hf.continuous.continuousOn
  have h1 : f m ≤ ∫ y in Ioc x (x + 1), f y := by
    have hc : ∫ _ in Ioc x (x + 1), f m = f m := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
          ENNReal.toReal_ofReal zero_le_one, one_mul]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf.integrable.integrableOn measurableSet_Ioc fun y hy => hm (Ioc_subset_Icc_self hy)
  exact (hf.pos m).trans_le (h1.trans (setIntegral_mono_set hf.integrable.integrableOn
    (ae_of_all _ hf.nonneg) (Eventually.of_forall Ioc_subset_Ioi_self)))

private lemma PosLogConcavePDF.hasDerivAt_cdf {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Iic z, f y) (f x) x := by
  have heq : (fun z => ∫ y in Iic z, f y) = fun z => (∫ y in Iic (0 : ℝ), f y) + ∫ y in (0 : ℝ)..z, f y :=
    funext fun z => by
      rcases le_total 0 z with hz | hz
      · rw [← Iic_union_Ioc_eq_Iic hz, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              hf.integrable.integrableOn hf.integrable.integrableOn, intervalIntegral.integral_of_le hz]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := z) (b := z) (c := 0) le_rfl)
          measurableSet_Ioc hf.integrable.integrableOn hf.integrable.integrableOn
        rw [Iic_union_Ioc_eq_Iic hz] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz]; linarith
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 x)
    (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuous.continuousAt).const_add _

private lemma PosLogConcavePDF.hasDerivAt_survival {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    HasDerivAt (fun z => ∫ y in Ioi z, f y) (-f x) x := by
  have heq : (fun z => ∫ y in Ioi z, f y) = fun z => 1 - ∫ y in Iic z, f y :=
    funext fun z => by linarith [hf.cdf_add_survival_eq_one z]
  rw [heq]; exact ((hf.hasDerivAt_cdf x).const_sub 1).congr_deriv (by ring)

private lemma PosLogConcavePDF.monotone_cdf_div {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Monotone (fun x => (∫ y in Iic x, f y) / f x) := by
  intro x₁ x₂ hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  have hshift : ∀ x : ℝ, (∫ y in Iic x, f y) / f x = ∫ t in Ici (0 : ℝ), f (x - t) / f x := fun x => by
    have h1 : ∫ y in Iic x, f y = ∫ t in Ici (0 : ℝ), f (x - t) := by
      have hpre : (fun t : ℝ => x - t) ⁻¹' Iic x = Ici (0 : ℝ) := by ext t; simp
      have hmp : MeasurePreserving (fun t : ℝ => x - t) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hemb : MeasurableEmbedding (fun t : ℝ => x - t) :=
        (Homeomorph.subLeft x).measurableEmbedding
      rw [← hpre, ← hmp.setIntegral_preimage_emb hemb]
    rw [h1, div_eq_mul_inv, mul_comm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t _ => by ring
  dsimp only; rw [hshift x₁, hshift x₂]
  have hint : ∀ x : ℝ, IntegrableOn (fun t => f (x - t) / f x) (Ici (0 : ℝ)) volume := fun x => by
    have h1 : Integrable (fun t => f (x - t)) volume := hf.integrable.comp_sub_left x
    exact (h1.div_const (f x)).integrableOn
  refine setIntegral_mono_on (hint x₁) (hint x₂) measurableSet_Ici fun t ht => ?_
  have ht0 : 0 ≤ t := ht
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [div_self (hf.pos _).ne']
  have hden : 0 < (x₂ - x₁) + t := by linarith
  let α : ℝ := (x₂ - x₁) / ((x₂ - x₁) + t)
  let β : ℝ := t / ((x₂ - x₁) + t)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hx) hden.le
  have hβ : 0 ≤ β := div_nonneg ht hden.le
  have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hden.ne']
  have hcomb1 : α • (x₁ - t) + β • x₂ = x₁ := by
    simp only [smul_eq_mul, α, β]; field_simp [hden.ne']; ring
  have hcomb2 : β • (x₁ - t) + α • x₂ = x₂ - t := by
    simp only [smul_eq_mul, α, β]; field_simp [hden.ne']; ring
  have hc1 := hf.concave_log.2 (mem_univ (x₁ - t)) (mem_univ x₂) hα hβ hαβ
  have hc2 := hf.concave_log.2 (mem_univ (x₁ - t)) (mem_univ x₂) hβ hα (by linarith)
  rw [hcomb1] at hc1; rw [hcomb2] at hc2
  simp only [smul_eq_mul] at hc1 hc2
  have hlog : Real.log (f (x₁ - t)) + Real.log (f x₂) ≤ Real.log (f x₁) + Real.log (f (x₂ - t)) := by
    have hsum : (β + α) * Real.log (f (x₁ - t)) + (α + β) * Real.log (f x₂) ≤
        Real.log (f x₁) + Real.log (f (x₂ - t)) := by linarith
    rw [show β + α = 1 by linarith, hαβ, one_mul, one_mul] at hsum; exact hsum
  have hprod : f (x₁ - t) * f x₂ ≤ f x₁ * f (x₂ - t) := by
    rw [← Real.log_mul (hf.pos _).ne' (hf.pos _).ne', ← Real.log_mul (hf.pos _).ne' (hf.pos _).ne'] at hlog
    exact (Real.log_le_log_iff (mul_pos (hf.pos _) (hf.pos _)) (mul_pos (hf.pos _) (hf.pos _))).mp hlog
  rw [div_le_div_iff₀ (hf.pos x₁) (hf.pos x₂)]
  linarith

private lemma PosLogConcavePDF.monotone_neg_survival_div {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Monotone (fun x => -((∫ y in Ioi x, f y) / f x)) := by
  -- Apply `monotone_cdf_div` to `g(x) = f(-x)`!
  have hg : PosLogConcavePDF (fun x => f (-x)) :=
    ⟨fun x => hf.pos (-x), hf.integrable.comp_neg,
     by rw [integral_neg_eq_self f]; exact hf.integral_eq_one,
     ⟨convex_univ, fun x _ y _ a b ha hb hab => by
       have := hf.concave_log.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
       have harg : a • (-x) + b • (-y) = -(a • x + b • y) := by simp only [smul_eq_mul]; ring
       rw [harg] at this
       exact this⟩⟩
  have hrel : ∀ x : ℝ, (∫ y in Ioi x, f y) / f x = (∫ y in Iic (-x), f (-y)) / f (-(-x)) := fun x => by
    rw [neg_neg]; congr 1
    have h1 : ∫ y in Ioi x, f y = ∫ y in Iio (-x), f (-y) := by
      have hpre : (fun y : ℝ => -y) ⁻¹' Ioi x = Iio (-x) := by ext y; simp
      have hmp : MeasurePreserving (fun y : ℝ => -y) volume volume := Measure.measurePreserving_neg (volume : Measure ℝ)
      rw [← hpre, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
    rw [h1, integral_Iic_eq_integral_Iio]
  intro x₁ x₂ hx
  dsimp only
  rw [hrel x₁, hrel x₂, neg_le_neg_iff]
  exact hg.monotone_cdf_div (neg_le_neg hx)

/-! ### 2. Right-Derivative Regularity of `PosLogConcavePDF` -/

private lemma PosLogConcavePDF.convex_neg_log {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ConvexOn ℝ univ (fun x => -Real.log (f x)) := hf.concave_log.neg

private lemma PosLogConcavePDF.hasDerivWithinAt_Ioi {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    HasDerivWithinAt f (f x * (-derivWithin (fun y => -Real.log (f y)) (Ioi x) x)) (Ioi x) x := by
  have hφ := hf.convex_neg_log
  have hhd : HasDerivWithinAt (fun y => -Real.log (f y))
      (derivWithin (fun y => -Real.log (f y)) (Ioi x) x) (Ioi x) x :=
    hφ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have hneg : HasDerivWithinAt (fun y => Real.log (f y))
      (-derivWithin (fun y => -Real.log (f y)) (Ioi x) x) (Ioi x) x :=
    hhd.fun_neg.congr (fun _ _ => (neg_neg _).symm) (neg_neg _).symm
  have hexp := hneg.exp
  have heq : (fun y => Real.exp (Real.log (f y))) = f := funext fun y => Real.exp_log (hf.pos y)
  rw [heq, Real.exp_log (hf.pos x)] at hexp
  exact hexp

private lemma PosLogConcavePDF.rightDeriv_eq {f : ℝ → ℝ} (hf : PosLogConcavePDF f) (x : ℝ) :
    derivWithin f (Ioi x) x = -f x * derivWithin (fun y => -Real.log (f y)) (Ioi x) x := by
  have h1 := (hf.hasDerivWithinAt_Ioi x).derivWithin (uniqueDiffWithinAt_Ioi x)
  linarith

private lemma PosLogConcavePDF.antitone_rightDeriv_div {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Antitone (fun x => derivWithin f (Ioi x) x / f x) := by
  intro a b hab
  dsimp only
  rw [hf.rightDeriv_eq a, hf.rightDeriv_eq b, neg_mul, neg_mul,
      neg_div, neg_div, mul_div_cancel_left₀ _ (hf.pos a).ne', mul_div_cancel_left₀ _ (hf.pos b).ne',
      neg_le_neg_iff]
  exact hf.convex_neg_log.monotoneOn_rightDeriv (by simp) (by simp) hab

private lemma PosLogConcavePDF.not_const_rightDeriv_div {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ a b : ℝ, a < b ∧ derivWithin f (Ioi b) b / f b < derivWithin f (Ioi a) a / f a := by
  obtain ⟨a, ha_lt, ha_neg⟩ := ((hf.tendsto_zero_atBot.eventually (gt_mem_nhds (hf.pos 0))).and
    (eventually_lt_atBot (0 : ℝ))).exists
  obtain ⟨b, hb_lt, hb_pos⟩ := ((hf.tendsto_zero_atTop.eventually (gt_mem_nhds (hf.pos 0))).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hφ := hf.convex_neg_log
  have ha_rd : derivWithin (fun y => -Real.log (f y)) (Ioi a) a < 0 :=
    (hφ.rightDeriv_le_slope_of_mem_interior (by simp) trivial ha_neg).trans_lt (by
      rw [slope_def_field]; exact div_neg_of_neg_of_pos
        (sub_neg.mpr (neg_lt_neg (Real.log_lt_log (hf.pos a) ha_lt))) (sub_pos.mpr ha_neg))
  have hb_rd : 0 < derivWithin (fun y => -Real.log (f y)) (Ioi b) b :=
    (div_pos (sub_pos.mpr (neg_lt_neg (Real.log_lt_log (hf.pos b) hb_lt)))
      (sub_pos.mpr hb_pos)).trans_le ((slope_def_field (fun y => -Real.log (f y)) 0 b ▸
        hφ.slope_le_leftDeriv_of_mem_interior trivial (by simp) hb_pos).trans
      (hφ.leftDeriv_le_rightDeriv_of_mem_interior (by simp)))
  refine ⟨a, b, ha_neg.trans hb_pos, ?_⟩
  rw [hf.rightDeriv_eq a, hf.rightDeriv_eq b, neg_mul, neg_mul,
      neg_div, neg_div, mul_div_cancel_left₀ _ (hf.pos a).ne', mul_div_cancel_left₀ _ (hf.pos b).ne']
  linarith

private lemma PosLogConcavePDF.exists_mode_rightDeriv {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    ∃ xStar : ℝ, (∀ x, f x ≤ f xStar) ∧ (∀ x < xStar, 0 ≤ derivWithin f (Ioi x) x) ∧
      (∀ x ≥ xStar, derivWithin f (Ioi x) x ≤ 0) := by
  obtain ⟨R₁, hR₁⟩ := (hf.tendsto_zero_atTop.eventually (Iic_mem_nhds (hf.pos 0))).exists_forall_of_atTop
  obtain ⟨R₂, hR₂⟩ := (hf.tendsto_zero_atBot.eventually (Iic_mem_nhds (hf.pos 0))).exists_forall_of_atBot
  set R : ℝ := max (max R₁ (-R₂)) 1; have hR : 0 ≤ R := zero_le_one.trans (le_max_right _ _)
  obtain ⟨xStar, -, hxStar_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -R ≤ R)) hf.continuous.continuousOn
  have hmax : ∀ x : ℝ, f x ≤ f xStar := fun x => by
    have h0 : f 0 ≤ f xStar := hxStar_max ⟨by linarith, hR⟩
    rcases lt_or_ge x (-R) with h1 | h1
    · exact (hR₂ x (by linarith [le_max_right R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1])).trans h0
    · exact (lt_or_ge R x).elim (fun h2 => (hR₁ x (by
        linarith [le_max_left R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1])).trans h0)
        fun h2 => hxStar_max ⟨h1, h2⟩
  have hφ := hf.convex_neg_log
  have hright_star : 0 ≤ derivWithin (fun y => -Real.log (f y)) (Ioi xStar) xStar :=
    ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hφ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))) (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field]
      have hlog_le : -Real.log (f xStar) ≤ -Real.log (f y) := neg_le_neg (Real.log_le_log (hf.pos y) (hmax y))
      exact div_nonneg (sub_nonneg.mpr hlog_le) (sub_nonneg.mpr hy.le))
  refine ⟨xStar, hmax, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hf.rightDeriv_eq x]; exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hf.pos x).le)
      ((hφ.rightDeriv_le_slope_of_mem_interior (by simp) trivial hx).trans (by
        rw [slope_def_field]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (neg_le_neg
          (Real.log_le_log (hf.pos x) (hmax x)))) (sub_nonneg.mpr hx.le)))
  · rw [hf.rightDeriv_eq x]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf.pos x).le)
      (hright_star.trans (hφ.monotoneOn_rightDeriv (by simp) (by simp) hx))

private lemma PosLogConcavePDF.measurable_rightDeriv {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Measurable (fun y => derivWithin f (Ioi y) y) := by
  rw [show (fun y => derivWithin f (Ioi y) y) = fun y => f y * (derivWithin f (Ioi y) y / f y)
    from funext fun y => (mul_div_cancel₀ _ (hf.pos y).ne').symm]
  exact hf.measurable.mul hf.antitone_rightDeriv_div.measurable

private lemma PosLogConcavePDF.integrableOn_rightDeriv_Icc {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (a b : ℝ) : IntegrableOn (fun y => derivWithin f (Ioi y) y) (Icc a b) volume := by
  set f' : ℝ → ℝ := fun y => derivWithin f (Ioi y) y
  obtain ⟨M, hM_pos, hM⟩ := hf.bddAbove; have hanti := hf.antitone_rightDeriv_div
  refine Integrable.of_bound hf.measurable_rightDeriv.aestronglyMeasurable
    (M * max |f' a / f a| |f' b / f b|)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_)
  rw [Real.norm_eq_abs, show f' y = f y * (f' y / f y) by rw [mul_div_cancel₀ _ (hf.pos y).ne'],
      abs_mul, abs_of_pos (hf.pos y)]
  exact mul_le_mul (hM y) (abs_le.mpr
    ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans (hanti hy.2)),
      (hanti hy.1).trans ((le_abs_self _).trans (le_max_left _ _))⟩)
    (abs_nonneg _) hM_pos.le

private lemma PosLogConcavePDF.intervalIntegral_rightDeriv_eq_sub {f : ℝ → ℝ}
    (hf : PosLogConcavePDF f) {a b : ℝ} (hab : a ≤ b) :
    ∫ y in a..b, derivWithin f (Ioi y) y = f b - f a := by
  have hhd : ∀ x ∈ Ioo a b, HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x := fun x _ => by
    have h1 := hf.hasDerivWithinAt_Ioi x
    rwa [show f x * (-derivWithin (fun y => -Real.log (f y)) (Ioi x) x) = derivWithin f (Ioi x) x by
      rw [hf.rightDeriv_eq x]; ring] at h1
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hf.continuous.continuousOn hhd
    (hf.integrableOn_rightDeriv_Icc a b |>.mono_set Ioc_subset_Icc_self |>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr)

private lemma PosLogConcavePDF.integrable_rightDeriv {f : ℝ → ℝ} (hf : PosLogConcavePDF f) :
    Integrable (fun x => derivWithin f (Ioi x) x) volume := by
  set f' : ℝ → ℝ := fun y => derivWithin f (Ioi y) y
  obtain ⟨xStar, _, hleft, hright⟩ := hf.exists_mode_rightDeriv
  refine integrableOn_univ.mp (Iic_union_Ioi (a := xStar) ▸ IntegrableOn.union ?_ ?_)
  · refine integrableOn_Iic_of_intervalIntegral_norm_bounded (f xStar) xStar
      (fun a => (hf.integrableOn_rightDeriv_Icc a xStar).mono_set Ioc_subset_Icc_self)
      tendsto_id ((eventually_le_atBot xStar).mono fun a ha => ?_)
    have hae : (fun y => ‖f' y‖) =ᵐ[volume.restrict (Ioc a xStar)] f' := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => Real.norm_of_nonneg (hleft y hy.2)
    rw [intervalIntegral.integral_of_le ha, integral_congr_ae hae,
        ← intervalIntegral.integral_of_le ha, hf.intervalIntegral_rightDeriv_eq_sub ha]
    linarith [hf.pos a]
  · refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (f xStar) xStar
      (fun b => (hf.integrableOn_rightDeriv_Icc xStar b).mono_set Ioc_subset_Icc_self)
      tendsto_id ((eventually_ge_atTop xStar).mono fun b hb => ?_)
    rw [intervalIntegral.integral_of_le hb, integral_congr_ae (ae_restrict_of_forall_mem
        measurableSet_Ioc fun y hy => Real.norm_of_nonpos (hright y hy.1.le)), integral_neg,
        ← intervalIntegral.integral_of_le hb, hf.intervalIntegral_rightDeriv_eq_sub hb]
    linarith [hf.pos b]

/-! ### 3. 1D Prékopa-Leindler Inequality & Log-Concave Convolution -/

private lemma prekopa_leindler_1d {F G H : ℝ → ℝ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hFc : Continuous F) (hGc : Continuous G) (hHc : Continuous H)
    (hFp : ∀ x, 0 < F x) (hGp : ∀ x, 0 < G x) (hHp : ∀ x, 0 < H x)
    (hFi : Integrable F volume) (hGi : Integrable G volume) (hHi : Integrable H volume)
    (hle : ∀ x y : ℝ, F x ^ (1 - θ) * G y ^ θ ≤ H ((1 - θ) * x + θ * y)) :
    (∫ x, F x) ^ (1 - θ) * (∫ x, G x) ^ θ ≤ ∫ x, H x := by
  have hpos_int : ∀ {P : ℝ → ℝ}, Continuous P → (∀ x, 0 < P x) → Integrable P volume → 0 < ∫ x, P x := by
    intro P hPc hPp hPi
    obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hPc.continuousOn
    have h1 : P m ≤ ∫ x in Ioc (0 : ℝ) 1, P x := by
      have hc : ∫ _ in Ioc (0 : ℝ) 1, P m = P m := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_mul]
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hPi.integrableOn measurableSet_Ioc fun x hx => hm (Ioc_subset_Icc_self hx)
    exact (hPp m).trans_le (h1.trans (setIntegral_le_integral hPi (ae_of_all _ fun x => (hPp x).le)))
  set A := ∫ x, F x; set B := ∫ x, G x
  have hA : 0 < A := hpos_int hFc hFp hFi
  have hB : 0 < B := hpos_int hGc hGp hGi
  -- Build quantile map `q : (0, 1) → ℝ` for any positive continuous integrable `P`
  have hquant : ∀ {P : ℝ → ℝ}, Continuous P → (∀ x, 0 < P x) → Integrable P volume →
      let I := ∫ x, P x
      ∃ u : ℝ → ℝ,
        (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (I / P (u s)) s) ∧
        StrictMonoOn u (Ioo (0 : ℝ) 1) ∧ ContinuousOn u (Ioo (0 : ℝ) 1) := by
    intro P hPc hPp hPi I
    have hI : 0 < I := hpos_int hPc hPp hPi
    let Φ : ℝ → ℝ := fun x => (∫ t in Iic x, P t) / I
    have hΦ_der : ∀ x, HasDerivAt Φ (P x / I) x := fun x => by
      have heq : (fun z => ∫ t in Iic z, P t) = fun z => (∫ t in Iic (0 : ℝ), P t) + ∫ t in (0 : ℝ)..z, P t :=
        funext fun z => by
          rcases le_total 0 z with hz | hz
          · rw [← Iic_union_Ioc_eq_Iic hz, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
                  hPi.integrableOn hPi.integrableOn, intervalIntegral.integral_of_le hz]
          · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := z) (b := z) (c := 0) le_rfl)
              measurableSet_Ioc hPi.integrableOn hPi.integrableOn
            rw [Iic_union_Ioc_eq_Iic hz] at h0
            rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz]; linarith
      have hd : HasDerivAt (fun z => ∫ t in Iic z, P t) (P x) x := by
        rw [heq]
        exact (intervalIntegral.integral_hasDerivAt_right (hPc.intervalIntegrable 0 x)
          (hPc.stronglyMeasurableAtFilter volume (𝓝 x)) hPc.continuousAt).const_add _
      exact hd.div_const I
    have hΦ_sm : StrictMono Φ := strictMono_of_deriv_pos fun x => by
      rw [(hΦ_der x).deriv]; exact div_pos (hPp x) hI
    have hΦ_c : Continuous Φ := continuous_iff_continuousAt.mpr fun x => (hΦ_der x).continuousAt
    have hΦ_bot : Tendsto Φ atBot (𝓝 0) := by
      have h0 := tendsto_integral_filter_of_dominated_convergence (F := fun r t => (Iic r).indicator P t)
        (f := fun _ => (0 : ℝ)) (bound := P) (l := atBot)
        (Eventually.of_forall fun _ => (hPi.indicator measurableSet_Iic).aestronglyMeasurable)
        (Eventually.of_forall fun r => ae_of_all _ fun t => by
          rw [Real.norm_eq_abs]; by_cases h : t ∈ Iic r
          · rw [Set.indicator_of_mem h, abs_of_pos (hPp t)]
          · rw [Set.indicator_of_notMem h, abs_zero]; exact (hPp t).le)
        hPi (ae_of_all _ fun t => tendsto_const_nhds.congr' ((eventually_lt_atBot t).mono fun r hr => by
          dsimp only; rw [Set.indicator_of_notMem (show t ∉ Iic r from not_le.mpr hr)]))
      have h0' : Tendsto (fun r => ∫ t in Iic r, P t) atBot (𝓝 0) := by
        simpa [integral_indicator measurableSet_Iic] using h0
      simpa [Φ, zero_div] using h0'.div_const I
    have hΦ_top : Tendsto Φ atTop (𝓝 1) := by
      have h1 := tendsto_integral_filter_of_dominated_convergence (F := fun r t => (Iic r).indicator P t)
        (f := P) (bound := P) (l := atTop)
        (Eventually.of_forall fun _ => (hPi.indicator measurableSet_Iic).aestronglyMeasurable)
        (Eventually.of_forall fun r => ae_of_all _ fun t => by
          rw [Real.norm_eq_abs]; by_cases h : t ∈ Iic r
          · rw [Set.indicator_of_mem h, abs_of_pos (hPp t)]
          · rw [Set.indicator_of_notMem h, abs_zero]; exact (hPp t).le)
        hPi (ae_of_all _ fun t => tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun r hr => by
          dsimp only; rw [Set.indicator_of_mem (show t ∈ Iic r from hr)]))
      have h1' : Tendsto (fun r => ∫ t in Iic r, P t) atTop (𝓝 I) := by
        simpa [integral_indicator measurableSet_Iic] using h1
      simpa [Φ, div_self hI.ne'] using h1'.div_const I
    have hΦ_surj : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ x, Φ x = s := fun s hs => by
      obtain ⟨x₁, hx₁⟩ := (hΦ_bot.eventually (gt_mem_nhds hs.1)).exists
      obtain ⟨x₂, hx₂⟩ := (hΦ_top.eventually (lt_mem_nhds hs.2)).exists
      have hle' : x₁ ≤ x₂ := hΦ_sm.le_iff_le.mp (hx₁.le.trans hx₂.le)
      obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle' hΦ_c.continuousOn ⟨hx₁.le, hx₂.le⟩
      exact ⟨x, hx⟩
    let u : ℝ → ℝ := Function.invFun Φ
    have hu_eq : ∀ s ∈ Ioo (0 : ℝ) 1, Φ (u s) = s := fun s hs =>
      Function.invFun_eq (hΦ_surj s hs)
    have hu_left : ∀ x, u (Φ x) = x := Function.leftInverse_invFun hΦ_sm.injective
    have hu_sm : StrictMonoOn u (Ioo (0 : ℝ) 1) := fun s₁ hs₁ s₂ hs₂ h12 => by
      by_contra h; push Not at h
      have := hΦ_sm.monotone h; rw [hu_eq s₁ hs₁, hu_eq s₂ hs₂] at this; linarith
    have hu_c : ContinuousOn u (Ioo (0 : ℝ) 1) := fun s hs => by
      have hcont_at : ContinuousAt u s := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        let x := u s
        have hx_eq : Φ x = s := hu_eq s hs
        have hlt1 : Φ (x - ε / 2) < s := hx_eq ▸ hΦ_sm (by linarith)
        have hlt2 : s < Φ (x + ε / 2) := hx_eq ▸ hΦ_sm (by linarith)
        let δ := min (min (s - Φ (x - ε / 2)) (Φ (x + ε / 2) - s)) (min s (1 - s))
        have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)) (lt_min hs.1 (sub_pos.mpr hs.2))
        refine ⟨δ, hδ, fun t ht => ?_⟩
        rw [Real.dist_eq] at ht ⊢
        have ht_mem : t ∈ Ioo (0 : ℝ) 1 := by
          have habs := abs_lt.mp ht
          have h1 : δ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
          have h2 : δ ≤ 1 - s := (min_le_right _ _).trans (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        have hlo : Φ (x - ε / 2) < t := by
          have := (abs_lt.mp ht).1
          have h1 : δ ≤ s - Φ (x - ε / 2) := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        have hhi : t < Φ (x + ε / 2) := by
          have := (abs_lt.mp ht).2
          have h2 : δ ≤ Φ (x + ε / 2) - s := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        have hu_lo : x - ε / 2 < u t := hΦ_sm.lt_iff_lt.mp (by rw [hu_eq t ht_mem]; exact hlo)
        have hu_hi : u t < x + ε / 2 := hΦ_sm.lt_iff_lt.mp (by rw [hu_eq t ht_mem]; exact hhi)
        rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      exact hcont_at.continuousWithinAt
    refine ⟨u, fun s hs => ?_, hu_sm, hu_c⟩
    have hder_u : HasDerivAt u (P (u s) / I)⁻¹ s :=
      (hΦ_der (u s)).of_local_left_inverse (hu_c.continuousAt (isOpen_Ioo.mem_nhds hs))
        (div_ne_zero (hPp _).ne' hI.ne')
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun t ht => hu_eq t ht)
    simpa [inv_div] using hder_u
  obtain ⟨u, hu_der, hu_sm, hu_c⟩ := hquant hFc hFp hFi
  obtain ⟨v, hv_der, hv_sm, hv_c⟩ := hquant hGc hGp hGi
  let w : ℝ → ℝ := fun s => (1 - θ) * u s + θ * v s
  let w' : ℝ → ℝ := fun s => (1 - θ) * (A / F (u s)) + θ * (B / G (v s))
  have hw_der : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w' s) s := fun s hs =>
    ((hu_der s hs).const_mul (1 - θ)).add ((hv_der s hs).const_mul θ)
  have hw'_c : ContinuousOn w' (Ioo (0 : ℝ) 1) :=
    (continuousOn_const.mul (continuousOn_const.div (hFc.comp_continuousOn hu_c) fun s _ => (hFp _).ne')).add
      (continuousOn_const.mul (continuousOn_const.div (hGc.comp_continuousOn hv_c) fun s _ => (hGp _).ne'))
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hpoint : ∀ s ∈ Ioo (0 : ℝ) 1, A ^ (1 - θ) * B ^ θ ≤ H (w s) * w' s := fun s hs => by
    have hamgm := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le
      (div_nonneg hA.le (hFp (u s)).le) (div_nonneg hB.le (hGp (v s)).le) (sub_add_cancel 1 θ)
    rw [Real.div_rpow hA.le (hFp _).le, Real.div_rpow hB.le (hGp _).le] at hamgm
    have hmul : A ^ (1 - θ) * B ^ θ / (F (u s) ^ (1 - θ) * G (v s) ^ θ) ≤ w' s := by
      simpa [div_mul_div_comm, w'] using hamgm
    have hden_pos : 0 < F (u s) ^ (1 - θ) * G (v s) ^ θ :=
      mul_pos (Real.rpow_pos_of_pos (hFp _) _) (Real.rpow_pos_of_pos (hGp _) _)
    have hw'_nn : 0 ≤ w' s := add_nonneg (mul_nonneg h1θ.le (div_nonneg hA.le (hFp _).le))
      (mul_nonneg hθ0.le (div_nonneg hB.le (hGp _).le))
    calc A ^ (1 - θ) * B ^ θ ≤ (F (u s) ^ (1 - θ) * G (v s) ^ θ) * w' s :=
          (div_le_iff₀ hden_pos).mp hmul |> fun h => by linarith
      _ ≤ H (w s) * w' s :=
          mul_le_mul_of_nonneg_right (hle (u s) (v s)) hw'_nn
  have heps : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), (1 - 2 * ε) * (A ^ (1 - θ) * B ^ θ) ≤ ∫ x, H x := fun ε hε => by
    have hsub : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 := fun s hs => ⟨hε.1.trans_le hs.1, hs.2.trans_lt (by linarith [hε.1])⟩
    have hcov : ∫ x in w ε..w (1 - ε), H x = ∫ s in ε..(1 - ε), H (w s) * w' s := by
      have h1 := intervalIntegral.integral_comp_mul_deriv' (f := w) (f' := w') (g := H)
        (a := ε) (b := 1 - ε)
        (fun s hs => hw_der s (hsub (by rwa [uIcc_of_le (by linarith [hε.2])] at hs)))
        (hw'_c.mono (by rw [uIcc_of_le (by linarith [hε.2])]; exact hsub))
        hHc.continuousOn
      simpa [mul_comm] using h1.symm
    have hle_int : (1 - 2 * ε) * (A ^ (1 - θ) * B ^ θ) ≤ ∫ s in ε..(1 - ε), H (w s) * w' s := by
      have hcont_prod : ContinuousOn (fun s => H (w s) * w' s) (Icc ε (1 - ε)) :=
        ((hHc.comp_continuousOn ((hu_c.const_mul (1 - θ)).add (hv_c.const_mul θ))).mul hw'_c).mono hsub
      have hmono := intervalIntegral.integral_mono_on (a := ε) (b := 1 - ε) (by linarith [hε.2])
        (intervalIntegrable_const (μ := volume)) (hcont_prod.intervalIntegrable_of_Icc (by linarith [hε.2]))
        fun s hs => hpoint s (hsub hs)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hw_le : w ε ≤ w (1 - ε) := by
      have h1 : u ε < u (1 - ε) := hu_sm (hsub ⟨le_rfl, by linarith [hε.2]⟩)
        (hsub ⟨by linarith [hε.2], le_rfl⟩) (by linarith [hε.2])
      have h2 : v ε < v (1 - ε) := hv_sm (hsub ⟨le_rfl, by linarith [hε.2]⟩)
        (hsub ⟨by linarith [hε.2], le_rfl⟩) (by linarith [hε.2])
      dsimp only [w]; nlinarith
    have hle_full : ∫ x in w ε..w (1 - ε), H x ≤ ∫ x, H x := by
      rw [intervalIntegral.integral_of_le hw_le]
      exact setIntegral_le_integral hHi (ae_of_all _ fun x => (hHp x).le)
    linarith
  have hlim : Tendsto (fun ε : ℝ => (1 - 2 * ε) * (A ^ (1 - θ) * B ^ θ)) (𝓝[>] 0)
      (𝓝 (A ^ (1 - θ) * B ^ θ)) := by
    have h0 : Tendsto (fun ε : ℝ => (1 - 2 * ε) * (A ^ (1 - θ) * B ^ θ)) (𝓝[>] 0)
        (𝓝 ((1 - 2 * (0 : ℝ)) * (A ^ (1 - θ) * B ^ θ))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds))).mul_const (A ^ (1 - θ) * B ^ θ)
    simpa using h0
  exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) heps)

private noncomputable def pdfConv (f g : ℝ → ℝ) (z : ℝ) : ℝ := ∫ y, f (z - y) * g y

private noncomputable def scaledPDF (c : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := |c|⁻¹ * f (y / c)

private lemma integrable_conv_sub_prod {p q : ℝ → ℝ} (hp_meas : Measurable p)
    (hq_meas : Measurable q) (hp_int : Integrable p volume) (hq_int : Integrable q volume) :
    Integrable (Function.uncurry fun w y : ℝ => p (w - y) * q y) (volume.prod volume) := by
  have hmeas : Measurable (Function.uncurry fun w y : ℝ => p (w - y) * q y) :=
    (hp_meas.comp (measurable_fst.sub measurable_snd)).mul (hq_meas.comp measurable_snd)
  have hinner : ∀ y : ℝ, ∫⁻ w, ‖p (w - y) * q y‖ₑ = (∫⁻ u, ‖p u‖ₑ) * ‖q y‖ₑ := fun y => by
    have hmp : Measurable fun w => ‖p (w - y)‖ₑ := (hp_meas.comp (measurable_sub_const y)).enorm
    simp_rw [enorm_mul]
    rw [lintegral_mul_const _ hmp, lintegral_sub_right_eq_self (fun u => ‖p u‖ₑ) y]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hmeas.enorm.aemeasurable]
  simp_rw [Function.uncurry, hinner, lintegral_const_mul _ hq_meas.enorm]
  exact ENNReal.mul_lt_top hp_int.2 hq_int.2

private lemma integrable_conv_slice {p q : ℝ → ℝ} {M : ℝ} (hp_meas : Measurable p)
    (hq_meas : Measurable q) (hq_int : Integrable q volume) (hp_bd : ∀ x, |p x| ≤ M) (w : ℝ) :
    Integrable (fun y => p (w - y) * q y) volume :=
  (hq_int.norm.const_mul M).mono'
    ((hp_meas.comp (measurable_const.sub measurable_id)).mul hq_meas).aestronglyMeasurable
    (ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hp_bd _) (abs_nonneg _))

private lemma continuous_conv_of_integrable_bounded {k h : ℝ → ℝ} {M : ℝ}
    (hk_int : Integrable k volume) (hh_cont : Continuous h) (hh_bd : ∀ x, |h x| ≤ M) :
    Continuous fun w => ∫ y, k y * h (w - y) :=
  continuous_of_dominated (F := fun w y => k y * h (w - y))
    (fun _ => hk_int.aestronglyMeasurable.mul
      (hh_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hh_bd _) (abs_nonneg _))
    (hk_int.norm.const_mul M)
    (ae_of_all _ fun y => (hh_cont.comp (continuous_sub_right y)).const_mul (k y))

private lemma posLogConcavePDF_scaledPDF {f : ℝ → ℝ} (hf : PosLogConcavePDF f) {c : ℝ} (hc : c ≠ 0) :
    PosLogConcavePDF (scaledPDF c f) := by
  have hc_pos : 0 < |c|⁻¹ := inv_pos.mpr (abs_pos.mpr hc)
  refine ⟨fun y => mul_pos hc_pos (hf.pos _), (hf.integrable.comp_div hc).const_mul |c|⁻¹, ?_, ?_⟩
  · simp_rw [scaledPDF, integral_const_mul, Measure.integral_comp_div f c, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hc).ne', one_mul, hf.integral_eq_one]
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [scaledPDF, smul_eq_mul, Real.log_mul hc_pos.ne' (hf.pos _).ne']
    have h1 := hf.concave_log.2 (mem_univ (x / c)) (mem_univ (y / c)) ha hb hab
    simp only [smul_eq_mul] at h1
    rw [show (a * x + b * y) / c = a * (x / c) + b * (y / c) by ring]
    have hconst : a * Real.log |c|⁻¹ + b * Real.log |c|⁻¹ = Real.log |c|⁻¹ := by
      rw [← add_mul, hab, one_mul]
    linarith

private lemma posLogConcavePDF_pdfConv {f g : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (hg : PosLogConcavePDF g) : PosLogConcavePDF (pdfConv f g) := by
  obtain ⟨Mf, _, hMf⟩ := hf.bddAbove
  have hMf' : ∀ x, |f x| ≤ Mf := fun x => by rw [abs_of_pos (hf.pos x)]; exact hMf x
  have hprod := integrable_conv_sub_prod hf.measurable hg.measurable hf.integrable hg.integrable
  have hpos : ∀ z, 0 < pdfConv f g z := fun z => by
    have hint := integrable_conv_slice hf.measurable hg.measurable hg.integrable hMf' z
    have hc : Continuous (fun y => f (z - y) * g y) :=
      (hf.continuous.comp (continuous_const.sub continuous_id)).mul hg.continuous
    obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
    have h1 : f (z - m) * g m ≤ ∫ y in Ioc (0 : ℝ) 1, f (z - y) * g y := by
      have hconst : ∫ _ in Ioc (0 : ℝ) 1, f (z - m) * g m = f (z - m) * g m := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_mul]
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hint.integrableOn measurableSet_Ioc fun y hy => hm (Ioc_subset_Icc_self hy)
    exact (mul_pos (hf.pos _) (hg.pos _)).trans_le
      (h1.trans (setIntegral_le_integral hint (ae_of_all _ fun y => mul_nonneg (hf.nonneg _) (hg.nonneg _))))
  have hone : ∫ z, pdfConv f g z = 1 := by
    simp_rw [pdfConv]; rw [integral_integral_swap hprod]
    simp_rw [integral_mul_const, integral_sub_right_eq_self f, hf.integral_eq_one, one_mul]
    exact hg.integral_eq_one
  refine ⟨hpos, hprod.integral_prod_left, hone, ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [show a = 1 by linarith]
  have ha_eq : a = 1 - b := by linarith
  have hb_lt1 : b < 1 := by linarith
  have hpl := prekopa_leindler_1d hb_pos hb_lt1
    (F := fun y => f (z₁ - y) * g y) (G := fun y => f (z₂ - y) * g y)
    (H := fun y => f ((a * z₁ + b * z₂) - y) * g y)
    ((hf.continuous.comp (continuous_const.sub continuous_id)).mul hg.continuous)
    ((hf.continuous.comp (continuous_const.sub continuous_id)).mul hg.continuous)
    ((hf.continuous.comp (continuous_const.sub continuous_id)).mul hg.continuous)
    (fun y => mul_pos (hf.pos _) (hg.pos _))
    (fun y => mul_pos (hf.pos _) (hg.pos _))
    (fun y => mul_pos (hf.pos _) (hg.pos _))
    (integrable_conv_slice hf.measurable hg.measurable hg.integrable hMf' z₁)
    (integrable_conv_slice hf.measurable hg.measurable hg.integrable hMf' z₂)
    (integrable_conv_slice hf.measurable hg.measurable hg.integrable hMf' (a * z₁ + b * z₂))
    (fun x y => by
      rw [← ha_eq]
      have hf_c := hf.concave_log.2 (mem_univ (z₁ - x)) (mem_univ (z₂ - y)) ha hb hab
      have hg_c := hg.concave_log.2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hf_c hg_c
      have harg : a * (z₁ - x) + b * (z₂ - y) = (a * z₁ + b * z₂) - (a * x + b * y) := by ring
      rw [harg] at hf_c
      have hlog : a * Real.log (f (z₁ - x) * g x) + b * Real.log (f (z₂ - y) * g y) ≤
          Real.log (f ((a * z₁ + b * z₂) - (a * x + b * y)) * g (a * x + b * y)) := by
        rw [Real.log_mul (hf.pos _).ne' (hg.pos _).ne', Real.log_mul (hf.pos _).ne' (hg.pos _).ne',
            Real.log_mul (hf.pos _).ne' (hg.pos _).ne']
        linarith
      have he := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (mul_pos (hf.pos _) (hg.pos _)), Real.exp_add,
          mul_comm a, mul_comm b,
          ← Real.rpow_def_of_pos (mul_pos (hf.pos _) (hg.pos _)),
          ← Real.rpow_def_of_pos (mul_pos (hf.pos _) (hg.pos _))] at he
      exact he)
  rw [← ha_eq] at hpl
  have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hpos z₁) a) (Real.rpow_pos_of_pos (hpos z₂) b)) hpl
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos z₁) a).ne' (Real.rpow_pos_of_pos (hpos z₂) b).ne',
      Real.log_rpow (hpos z₁), Real.log_rpow (hpos z₂)] at hlog
  simpa [smul_eq_mul, pdfConv, mul_comm] using hlog

/-! ### 4. `C¹` Regularity of Convolutions and Efron's Theorem -/

private lemma hasDerivAt_conv_of_continuous_bounded {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, |h x| ≤ M)
    (hh_int : Integrable h volume) (z : ℝ) :
    HasDerivAt (fun w => ∫ y, f (w - y) * h y)
      (∫ y, derivWithin f (Ioi y) y * h (z - y)) z := by
  obtain ⟨M_h, hM_h⟩ := hh_bdd; obtain ⟨M_f, _, hM_f0⟩ := hf.bddAbove
  have hM_f : ∀ x, |f x| ≤ M_f := fun x => by rw [abs_of_pos (hf.pos x)]; exact hM_f0 x
  set f' : ℝ → ℝ := fun y => derivWithin f (Ioi y) y
  have hf'_int := hf.integrable_rightDeriv
  set F : ℝ → ℝ := fun w => ∫ y, f (w - y) * h y; set G : ℝ → ℝ := fun w => ∫ y, f' y * h (w - y)
  have hG_cont := continuous_conv_of_integrable_bounded hf'_int hh_cont hM_h
  have hprod := integrable_conv_sub_prod hf.measurable_rightDeriv hh_cont.measurable hf'_int hh_int
  have hG_eq (w) : G w = ∫ y, f' (w - y) * h y := by
    simpa only [G, sub_sub_cancel] using (integral_sub_left_eq_self (fun u => f' u * h (w - u)) volume w).symm
  have hftc (a b : ℝ) (hab : a ≤ b) : ∫ w in a..b, G w = F b - F a := by
    rw [intervalIntegral.integral_of_le hab,
        show ∫ w in Ioc a b, G w = ∫ w in Ioc a b, ∫ y, f' (w - y) * h y from by simp_rw [hG_eq],
        integral_integral_swap (hprod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)),
        integral_congr_ae (ae_of_all _ fun y => show _ = f (b - y) * h y - f (a - y) * h y by
          rw [integral_mul_const, ← intervalIntegral.integral_of_le hab,
              intervalIntegral.integral_comp_sub_right f' y,
              hf.intervalIntegral_rightDeriv_eq_sub (sub_le_sub_right hab y), sub_mul])]
    exact integral_sub (integrable_conv_slice hf.measurable hh_cont.measurable hh_int hM_f b)
      (integrable_conv_slice hf.measurable hh_cont.measurable hh_int hM_f a)
  rw [show F = fun w => F 0 + ∫ t in (0 : ℝ)..w, G t from funext fun w => (le_total 0 w).elim
    (fun hw => by rw [hftc 0 w hw]; ring)
    (fun hw => by rw [intervalIntegral.integral_symm, hftc w 0 hw]; ring)]
  exact (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 z)
    (hG_cont.stronglyMeasurableAtFilter volume (𝓝 z)) hG_cont.continuousAt).const_add (F 0)

private lemma contDiff_conv_of_continuous_bounded {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_bdd : ∃ M : ℝ, ∀ x : ℝ, |h x| ≤ M)
    (hh_int : Integrable h volume) :
    ContDiff ℝ 1 (fun z => ∫ y, f (z - y) * h y) := by
  have hd := hasDerivAt_conv_of_continuous_bounded hf hh_cont hh_bdd hh_int
  obtain ⟨_, hM_h⟩ := hh_bdd
  refine contDiff_one_iff_deriv.mpr ⟨fun z => (hd z).differentiableAt, ?_⟩
  simpa only [show deriv (fun w => ∫ y, f (w - y) * h y) =
      fun z => ∫ y, derivWithin f (Ioi y) y * h (z - y) from funext fun z => (hd z).deriv]
    using continuous_conv_of_integrable_bounded hf.integrable_rightDeriv hh_cont hM_h

private lemma contDiff_pdfConv {f g : ℝ → ℝ} (hf : PosLogConcavePDF f) (hg : PosLogConcavePDF g) :
    ContDiff ℝ 1 (pdfConv f g) := by
  obtain ⟨Mg, _, hMg⟩ := hg.bddAbove
  exact contDiff_conv_of_continuous_bounded hf hg.continuous
    ⟨Mg, fun x => by rw [abs_of_pos (hg.pos x)]; exact hMg x⟩ hg.integrable

private noncomputable def condMeanConvPDF (fU fV : ℝ → ℝ) (w : ℝ) : ℝ :=
  (∫ v, (w - v) * fU (w - v) * fV v) / (∫ v, fU (w - v) * fV v)

private lemma condMeanConvPDF_num_eq (fU fV : ℝ → ℝ) (w : ℝ) :
    (∫ v, (w - v) * fU (w - v) * fV v) = ∫ u, fV (w - u) * (u * fU u) := by
  have h := integral_sub_left_eq_self (fun u => fV (w - u) * (u * fU u)) volume w
  rwa [show (fun x => fV (w - (w - x)) * ((w - x) * fU (w - x))) =
    fun v => (w - v) * fU (w - v) * fV v from funext fun x => by rw [sub_sub_cancel]; ring] at h

private lemma condMeanConvPDF_den_eq_symm (fU fV : ℝ → ℝ) (w : ℝ) :
    (∫ v, fU (w - v) * fV v) = ∫ v, fV (w - v) * fU v := by
  have h := integral_sub_left_eq_self (fun u => fV (w - u) * fU u) volume w
  rwa [show (fun x => fV (w - (w - x)) * fU (w - x)) = fun v => fU (w - v) * fV v from
    funext fun x => by rw [sub_sub_cancel, mul_comm]] at h

private lemma contDiff_condMeanConvPDF {fU fV : ℝ → ℝ} (hfU : PosLogConcavePDF fU)
    (hfV : PosLogConcavePDF fV) : ContDiff ℝ 1 (condMeanConvPDF fU fV) := by
  obtain ⟨MU1, _, hMU1⟩ := hfU.bddAbove_abs_mul
  have h1 : Integrable (fun u => u * fU u) volume := by simpa only [pow_one] using hfU.integrable_pow_mul 1
  have hnum : ContDiff ℝ 1 (fun w => ∫ u, fV (w - u) * (u * fU u)) :=
    contDiff_conv_of_continuous_bounded hfV (continuous_id.mul hfU.continuous) ⟨MU1, hMU1⟩ h1
  have hconv := posLogConcavePDF_pdfConv hfU hfV
  rw [show condMeanConvPDF fU fV = fun w => (∫ u, fV (w - u) * (u * fU u)) / pdfConv fU fV w from
    funext fun w => by rw [condMeanConvPDF, condMeanConvPDF_num_eq, pdfConv]]
  exact hnum.div (contDiff_pdfConv hfU hfV) fun w => (hconv.pos w).ne'

private lemma condMeanConvPDF_add_symm {fU fV : ℝ → ℝ} (hfU : PosLogConcavePDF fU)
    (hfV : PosLogConcavePDF fV) (w : ℝ) :
    condMeanConvPDF fU fV w + condMeanConvPDF fV fU w = w := by
  obtain ⟨MU, _, hMU0⟩ := hfU.bddAbove; obtain ⟨MU1, _, hMU1⟩ := hfU.bddAbove_abs_mul
  have hMU : ∀ x, |fU x| ≤ MU := fun x => by rw [abs_of_pos (hfU.pos x)]; exact hMU0 x
  have hint1 : Integrable (fun v => (w - v) * fU (w - v) * fV v) volume :=
    (integrable_conv_slice (measurable_id.mul hfU.measurable) hfV.measurable hfV.integrable
      hMU1 w).congr (ae_of_all _ fun _ => by dsimp only [Pi.mul_apply, id_eq])
  have hint2 : Integrable (fun v => v * (fU (w - v) * fV v)) volume :=
    (((integrable_conv_slice hfU.measurable hfV.measurable hfV.integrable hMU w).const_mul
      w).sub hint1).congr (ae_of_all _ fun _ => by simp only [Pi.sub_apply]; ring)
  have hsymm : (∫ u, (w - u) * fV (w - u) * fU u) = ∫ v, v * (fU (w - v) * fV v) := by
    have h := integral_sub_left_eq_self (fun v => v * (fU (w - v) * fV v)) volume w
    rwa [show (fun x => (w - x) * (fU (w - (w - x)) * fV (w - x))) = fun u => (w - u) * fV (w - u) *
      fU u from funext fun x => by rw [sub_sub_cancel]; ring] at h
  have hconv := posLogConcavePDF_pdfConv hfU hfV
  rw [condMeanConvPDF, condMeanConvPDF, condMeanConvPDF_den_eq_symm fV fU w, hsymm,
      ← add_div, ← integral_add hint1 hint2, show (fun v => (w - v) * fU (w - v) * fV v +
        v * (fU (w - v) * fV v)) = fun v => w * (fU (w - v) * fV v) from funext fun _ => by ring,
      integral_const_mul, mul_div_cancel_right₀ _ (by simpa only [pdfConv] using (hconv.pos w).ne')]

private lemma deriv_pos_condMeanConvPDF {fU fV : ℝ → ℝ} (hfU : PosLogConcavePDF fU)
    (hfV : PosLogConcavePDF fV) (w : ℝ) : 0 < deriv (condMeanConvPDF fU fV) w := by
  set rV : ℝ → ℝ := fun v => derivWithin fV (Ioi v) v / fV v
  set p : ℝ → ℝ := fun v => fU (w - v) * fV v
  have hp_pos (v) : 0 < p v := mul_pos (hfU.pos _) (hfV.pos _)
  have hp_cont : Continuous p := (hfU.continuous.comp (continuous_const.sub continuous_id)).mul hfV.continuous
  obtain ⟨MU, _, hMU0⟩ := hfU.bddAbove; obtain ⟨MU1, _, hMU1⟩ := hfU.bddAbove_abs_mul
  have hMU : ∀ x, |fU x| ≤ MU := fun x => by rw [abs_of_pos (hfU.pos x)]; exact hMU0 x
  have hfV'_int := hfV.integrable_rightDeriv
  have hU1_int : Integrable (fun u => u * fU u) volume := by simpa only [pow_one] using hfU.integrable_pow_mul 1
  have hr (v) : rV v * fV v = derivWithin fV (Ioi v) v := div_mul_cancel₀ _ (hfV.pos v).ne'
  have hN_deriv : HasDerivAt (fun z => ∫ v, (z - v) * fU (z - v) * fV v)
      (∫ v, (w - v) * rV v * p v) w := by
    simp_rw [condMeanConvPDF_num_eq fU fV]
    exact (hasDerivAt_conv_of_continuous_bounded hfV (continuous_id.mul hfU.continuous)
      ⟨MU1, hMU1⟩ hU1_int w).congr_deriv (integral_congr_ae (ae_of_all _ fun v => by
        dsimp only [p, Pi.mul_apply, id_eq]; rw [← hr v]; ring))
  have hD_deriv : HasDerivAt (fun z => ∫ v, fU (z - v) * fV v) (∫ v, rV v * p v) w := by
    simp_rw [condMeanConvPDF_den_eq_symm fU fV]
    exact (hasDerivAt_conv_of_continuous_bounded hfV hfU.continuous ⟨MU, hMU⟩ hfU.integrable w).congr_deriv
      (integral_congr_ae (ae_of_all _ fun v => by dsimp only [p]; rw [← hr v]; ring))
  have hD_pos : 0 < ∫ v, p v := by
    simpa only [pdfConv, p] using (posLogConcavePDF_pdfConv hfU hfV).pos w
  have hquot := hN_deriv.fun_div hD_deriv hD_pos.ne'
  change HasDerivAt (condMeanConvPDF fU fV) _ w at hquot
  refine hquot.deriv ▸ div_pos ?_ (sq_pos_of_pos hD_pos)
  have hint_p := integrable_conv_slice hfU.measurable hfV.measurable hfV.integrable hMU w
  have hint_wp : Integrable (fun v => (w - v) * p v) volume :=
    (integrable_conv_slice (measurable_id.mul hfU.measurable) hfV.measurable hfV.integrable
      hMU1 w).congr (ae_of_all _ fun _ => by dsimp only [p, Pi.mul_apply, id_eq]; ring)
  have hint_rp : Integrable (fun v => rV v * p v) volume := (integrable_conv_slice hfU.measurable
    hfV.measurable_rightDeriv hfV'_int hMU w).congr (ae_of_all _ fun v => by dsimp only [p]; rw [← hr v]; ring)
  have hint_wrp : Integrable (fun v => (w - v) * rV v * p v) volume :=
    (integrable_conv_slice (measurable_id.mul hfU.measurable) hfV.measurable_rightDeriv
      hfV'_int hMU1 w).congr (ae_of_all _ fun v => by dsimp only [p, Pi.mul_apply, id_eq]; rw [← hr v]; ring)
  set μ2 : Measure (ℝ × ℝ) := volume.prod volume
  set F : ℝ × ℝ → ℝ := fun z =>
    ((w - z.1) * rV z.1 * p z.1) * p z.2 - ((w - z.1) * p z.1) * (rV z.2 * p z.2)
  set Φ : ℝ × ℝ → ℝ := fun z => (z.2 - z.1) * (rV z.1 - rV z.2) * p z.1 * p z.2
  have hF_int : Integrable F μ2 := (hint_wrp.mul_prod hint_p).sub (hint_wp.mul_prod hint_rp)
  have hF_swap : Integrable (F ∘ Prod.swap) μ2 := ((Measure.measurePreserving_swap (μ := volume)
    (ν := volume)).integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hF_int
  have hΦ_eq : Φ = F + F ∘ Prod.swap := funext fun z => by
    dsimp only [Φ, F, Pi.add_apply, Function.comp_apply, Prod.swap]; ring
  have hΦ_int : Integrable Φ μ2 := hΦ_eq ▸ hF_int.add hF_swap
  have hnum_eq : (∫ v, (w - v) * rV v * p v) * (∫ v, p v) -
      (∫ v, (w - v) * p v) * (∫ v, rV v * p v) = (1 / 2 : ℝ) * ∫ z, Φ z ∂μ2 := by
    have hswap := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding F
    have hsum := (integral_congr_ae (ae_of_all _ fun z => congrFun hΦ_eq z)).trans
      (integral_add hF_int hF_swap)
    rw [← integral_prod_mul (fun v => (w - v) * rV v * p v) p,
        ← integral_prod_mul (fun v => (w - v) * p v) (fun v => rV v * p v),
        ← integral_sub (hint_wrp.mul_prod hint_p) (hint_wp.mul_prod hint_rp)]
    dsimp only [Function.comp_apply] at hsum hswap; linarith
  rw [show (∫ v, (w - v) * fU (w - v) * fV v) = ∫ v, (w - v) * p v from
      integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _), hnum_eq]
  refine mul_pos (by norm_num) ?_
  have hanti := hfV.antitone_rightDeriv_div
  have hΦ_nn : ∀ z : ℝ × ℝ, 0 ≤ Φ z := fun z => mul_nonneg (mul_nonneg ((le_total z.1 z.2).elim
    (fun h => mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hanti h))) (fun h =>
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hanti h))))
    (hp_pos z.1).le) (hp_pos z.2).le
  obtain ⟨a, b, hab, hrab⟩ := hfV.not_const_rightDeriv_div
  obtain ⟨m₁, _, hm₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (sub_one_lt a).le) hp_cont.continuousOn
  obtain ⟨m₂, _, hm₂⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (lt_add_one b).le) hp_cont.continuousOn
  set S : Set (ℝ × ℝ) := Ioc (a - 1) a ×ˢ Ioc b (b + 1)
  have hμS : μ2 S = 1 := by simp [S, μ2, Measure.prod_prod]
  refine ((show 0 < ∫ _ in S, (b - a) * (rV a - rV b) * (p m₁ * p m₂) ∂μ2 by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hμS]
      exact mul_pos (by simp) (mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hrab))
        (mul_pos (hp_pos m₁) (hp_pos m₂)))).trans_le
    (setIntegral_mono_on (integrableOn_const (hs := by simp [hμS])) hΦ_int.integrableOn
      (measurableSet_Ioc.prod measurableSet_Ioc) fun z ⟨hz1, hz2⟩ => ?_)).trans_le
    (setIntegral_le_integral hΦ_int (ae_of_all _ hΦ_nn))
  have h12 : (b - a) * (rV a - rV b) ≤ (z.2 - z.1) * (rV z.1 - rV z.2) := mul_le_mul
    (by linarith [hz1.2, hz2.1]) (by linarith [hanti hz1.2, hanti hz2.1.le])
    (sub_nonneg.mpr hrab.le) (by linarith [hz1.2, hz2.1, hab])
  exact (mul_le_mul h12 (mul_le_mul (hm₁ (Ioc_subset_Icc_self hz1)) (hm₂
    (Ioc_subset_Icc_self hz2)) (hp_pos m₂).le (hp_pos z.1).le) (mul_nonneg (hp_pos m₁).le
    (hp_pos m₂).le) (mul_nonneg (by linarith [hz1.2, hz2.1, hab])
    (by linarith [hanti hz1.2, hanti hz2.1.le, hrab]))).trans_eq (by dsimp only [Φ]; ring)

private lemma deriv_lt_one_condMeanConvPDF {fU fV : ℝ → ℝ} (hfU : PosLogConcavePDF fU)
    (hfV : PosLogConcavePDF fV) (w : ℝ) : deriv (condMeanConvPDF fU fV) w < 1 := by
  have h1 := (((contDiff_condMeanConvPDF hfU hfV).differentiable one_ne_zero w).hasDerivAt.add
    ((contDiff_condMeanConvPDF hfV hfU).differentiable one_ne_zero w).hasDerivAt).deriv
  rw [show (condMeanConvPDF fU fV + condMeanConvPDF fV fU) = id from
    funext fun z => condMeanConvPDF_add_symm hfU hfV z, deriv_id] at h1
  linarith [deriv_pos_condMeanConvPDF hfV hfU w]

/-! ### 5. Bridge to `LiqProvision.Oligopoly` (`dens M` and `condMean M`) -/

private lemma dens_eq_pdfConv {M : Params} (hγc : 0 < M.γc) :
    dens M = pdfConv M.fS (scaledPDF (-M.γc) M.fM) := by
  funext y; unfold dens kernel pdfConv scaledPDF
  have h1 := integral_sub_left_eq_self (fun s => M.fS s * (M.fM ((s - y) / M.γc) / M.γc)) volume y
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [abs_neg, abs_of_pos hγc, show (y - v - y) / M.γc = v / -M.γc by ring]; ring

private lemma condMean_eq_condMeanConvPDF {M : Params} (hγc : 0 < M.γc) :
    condMean M = condMeanConvPDF M.fS (scaledPDF (-M.γc) M.fM) := by
  funext y; unfold condMean kernel condMeanConvPDF scaledPDF
  rw [show dens M y = ∫ v, M.fS (y - v) * (|-M.γc|⁻¹ * M.fM (v / -M.γc)) from
    congrFun (dens_eq_pdfConv hγc) y]
  congr 1
  have h1 := integral_sub_left_eq_self (fun s => s * (M.fS s * (M.fM ((s - y) / M.γc) / M.γc))) volume y
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [abs_neg, abs_of_pos hγc, show (y - v - y) / M.γc = v / -M.γc by ring]; ring


lemma dens_props_of_standing (M : Params) (hS : M.Standing) (h21 : M.Assumption21) :
    (∀ y, 0 < dens M y) ∧ Continuous (dens M) ∧ Integrable (dens M) volume ∧
      Integrable (fun y : ℝ => y ^ 2 * dens M y) volume ∧
      ContDiff ℝ 1 (condMean M) ∧ (∃ C > 0, ∀ y : ℝ, |condMean M y| ≤ C * (1 + |y|)) := by
  have hfS := PosLogConcavePDF.of_standing hS.2.2.2.1 h21.1
  have hfM := posLogConcavePDF_scaledPDF (PosLogConcavePDF.of_standing hS.2.2.2.2 h21.2)
    (neg_ne_zero.mpr hS.2.1.ne')
  have hf_lc : PosLogConcavePDF (dens M) := dens_eq_pdfConv hS.2.1 ▸ posLogConcavePDF_pdfConv hfS hfM
  have hg_cd : ContDiff ℝ 1 (condMean M) := condMean_eq_condMeanConvPDF hS.2.1 ▸ contDiff_condMeanConvPDF hfS hfM
  have hg_pos : ∀ y, 0 < deriv (condMean M) y := fun y =>
    condMean_eq_condMeanConvPDF hS.2.1 ▸ deriv_pos_condMeanConvPDF hfS hfM y
  have hg_lt1 : ∀ y, deriv (condMean M) y < 1 := fun y =>
    condMean_eq_condMeanConvPDF hS.2.1 ▸ deriv_lt_one_condMeanConvPDF hfS hfM y
  have hg_lin : ∃ C > 0, ∀ y : ℝ, |condMean M y| ≤ C * (1 + |y|) := by
    refine ⟨|condMean M 0| + 1, by positivity, fun y => ?_⟩
    have hdiff : |condMean M y - condMean M 0| ≤ |y| := by
      rcases le_total 0 y with hy | hy
      · rcases eq_or_lt_of_le hy with rfl | hlt
        · simp
        · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope (condMean M) hlt hg_cd.continuous.continuousOn
            (hg_cd.differentiable one_ne_zero).differentiableOn
          have h1 : condMean M y - condMean M 0 = deriv (condMean M) ξ * y := by
            rw [sub_zero] at hξ; exact (div_eq_iff hlt.ne').mp hξ.symm
          rw [h1, abs_mul, abs_of_pos (hg_pos ξ), abs_of_pos hlt]
          nlinarith [hg_lt1 ξ]
      · rcases eq_or_lt_of_le hy with rfl | hlt
        · simp
        · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope (condMean M) hlt hg_cd.continuous.continuousOn
            (hg_cd.differentiable one_ne_zero).differentiableOn
          have h1 : condMean M 0 - condMean M y = deriv (condMean M) ξ * (-y) := by
            rw [zero_sub] at hξ; exact (div_eq_iff (neg_pos.mpr hlt).ne').mp hξ.symm
          rw [abs_sub_comm, h1, abs_mul, abs_of_pos (hg_pos ξ), abs_of_pos (neg_pos.mpr hlt), abs_of_neg hlt]
          nlinarith [hg_lt1 ξ]
    have htri : |condMean M y| ≤ |condMean M 0| + |y| := by
      calc |condMean M y| = |(condMean M y - condMean M 0) + condMean M 0| := by ring_nf
        _ ≤ |condMean M y - condMean M 0| + |condMean M 0| := abs_add_le _ _
        _ ≤ |y| + |condMean M 0| := by linarith
        _ = |condMean M 0| + |y| := add_comm _ _
    nlinarith [abs_nonneg (condMean M 0), abs_nonneg y]
  exact ⟨hf_lc.pos, hf_lc.continuous, hf_lc.integrable, hf_lc.integrable_pow_mul 2, hg_cd, hg_lin⟩


lemma PosLogConcavePDF.deriv_cdf_div_nonneg {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (hf_cd : ContDiff ℝ 1 f) (y : ℝ) :
    0 ≤ deriv (fun u => (∫ t in Iic u, f t) / f u) y := by
  have hhd := (hf.hasDerivAt_cdf y).fun_div (hf_cd.differentiable one_ne_zero y).hasDerivAt (hf.pos y).ne'
  have hmono := hf.monotone_cdf_div
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * (((∫ s in Iic (y + t), f s) / f (y + t)) - (∫ s in Iic y, f s) / f y))
      (𝓝[>] 0) (𝓝 (deriv (fun u => (∫ t in Iic u, f t) / f u) y)) := by
    have h1 := hhd.tendsto_slope_zero_right
    rw [hhd.deriv]; simpa [smul_eq_mul] using h1
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (hmono (by linarith)))

lemma PosLogConcavePDF.deriv_cdf_div_eq {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (hf_cd : ContDiff ℝ 1 f) (y : ℝ) :
    deriv (fun u => (∫ t in Iic u, f t) / f u) y =
      (f y ^ 2 - (∫ t in Iic y, f t) * deriv f y) / f y ^ 2 := by
  have hhd := (hf.hasDerivAt_cdf y).fun_div (hf_cd.differentiable one_ne_zero y).hasDerivAt (hf.pos y).ne'
  rw [hhd.deriv]; ring

lemma PosLogConcavePDF.deriv_neg_survival_div_nonneg {f : ℝ → ℝ} (hf : PosLogConcavePDF f)
    (hf_cd : ContDiff ℝ 1 f) (y : ℝ) :
    0 ≤ deriv (fun u => -((∫ t in Ioi u, f t) / f u)) y := by
  have hhd := ((hf.hasDerivAt_survival y).fun_div (hf_cd.differentiable one_ne_zero y).hasDerivAt (hf.pos y).ne').fun_neg
  have hmono := hf.monotone_neg_survival_div
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * (-((∫ s in Ioi (y + t), f s) / f (y + t)) - -((∫ s in Ioi y, f s) / f y)))
      (𝓝[>] 0) (𝓝 (deriv (fun u => -((∫ t in Ioi u, f t) / f u)) y)) := by
    have h1 := hhd.tendsto_slope_zero_right
    rw [hhd.deriv]; simpa [smul_eq_mul] using h1
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 < t := ht
  exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (hmono (by linarith)))

lemma strictMono_inv_continuousOn {φ ψ : ℝ → ℝ} {I J : Set ℝ}
    (hφ : StrictMonoOn φ I) (hψ_mem : ∀ y ∈ J, ψ y ∈ I) (hright : ∀ y ∈ J, φ (ψ y) = y)
    (hI_conv : Convex ℝ I) : ContinuousOn ψ J := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hleft : ∃ δ₁ > 0, ∀ z ∈ J, y - δ₁ < z → z ≤ y → ψ y - ε < ψ z := by
    by_cases hex : ∃ z₀ ∈ J, z₀ < y ∧ ψ z₀ ≤ ψ y - ε / 2
    · obtain ⟨z₀, hz₀J, _, hz₀_le⟩ := hex
      have hx_mem : ψ y - ε / 2 ∈ I :=
        hI_conv.ordConnected.out (hψ_mem z₀ hz₀J) (hψ_mem y hy) ⟨hz₀_le, by linarith⟩
      have hφ_lt : φ (ψ y - ε / 2) < y := by
        calc φ (ψ y - ε / 2) < φ (ψ y) := hφ hx_mem (hψ_mem y hy) (by linarith)
          _ = y := hright y hy
      refine ⟨y - φ (ψ y - ε / 2), sub_pos.mpr hφ_lt, fun z hz hgt _ => ?_⟩
      have hlt : ψ y - ε / 2 < ψ z := by
        by_contra hle; push Not at hle
        have := hφ.monotoneOn (hψ_mem z hz) hx_mem hle
        rw [hright z hz] at this; linarith
      linarith
    · push Not at hex
      refine ⟨1, zero_lt_one, fun z hz _ hzy => ?_⟩
      rcases eq_or_lt_of_le hzy with rfl | hlt
      · linarith
      · linarith [hex z hz hlt]
  have hright_b : ∃ δ₂ > 0, ∀ z ∈ J, y ≤ z → z < y + δ₂ → ψ z < ψ y + ε := by
    by_cases hex : ∃ z₀ ∈ J, y < z₀ ∧ ψ y + ε / 2 ≤ ψ z₀
    · obtain ⟨z₀, hz₀J, _, hz₀_ge⟩ := hex
      have hx_mem : ψ y + ε / 2 ∈ I :=
        hI_conv.ordConnected.out (hψ_mem y hy) (hψ_mem z₀ hz₀J) ⟨by linarith, hz₀_ge⟩
      have hφ_gt : y < φ (ψ y + ε / 2) := by
        calc y = φ (ψ y) := (hright y hy).symm
          _ < φ (ψ y + ε / 2) := hφ (hψ_mem y hy) hx_mem (by linarith)
      refine ⟨φ (ψ y + ε / 2) - y, sub_pos.mpr hφ_gt, fun z hz _ hltz => ?_⟩
      have hlt : ψ z < ψ y + ε / 2 := by
        by_contra hge; push Not at hge
        have := hφ.monotoneOn hx_mem (hψ_mem z hz) hge
        rw [hright z hz] at this; linarith
      linarith
    · push Not at hex
      refine ⟨1, zero_lt_one, fun z hz hyz _ => ?_⟩
      rcases eq_or_lt_of_le hyz with rfl | hlt
      · linarith
      · linarith [hex z hz hlt]
  obtain ⟨δ₁, hδ₁, hL⟩ := hleft
  obtain ⟨δ₂, hδ₂, hR⟩ := hright_b
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hdist => ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have hd1 : y - δ₁ < z := by linarith [min_le_left δ₁ δ₂]
  have hd2 : z < y + δ₂ := by linarith [min_le_right δ₁ δ₂]
  rcases le_total z y with hzy | hyz
  · have hψ_le : ψ z ≤ ψ y := by
      by_contra hgt; push Not at hgt
      have := hφ (hψ_mem y hy) (hψ_mem z hz) hgt
      rw [hright y hy, hright z hz] at this; linarith
    exact ⟨by linarith [hL z hz hd1 hzy], by linarith⟩
  · have hψ_ge : ψ y ≤ ψ z := by
      by_contra hlt; push Not at hlt
      have := hφ (hψ_mem z hz) (hψ_mem y hy) hlt
      rw [hright y hy, hright z hz] at this; linarith
    exact ⟨by linarith, by linarith [hR z hz hyz hd2]⟩


lemma exists_pos_one_sub_deriv_of_params (M : Params) (hS : M.Standing) (h21 : M.Assumption21)
    (h37 : M.Assumption37) :
    ∃ δ > (0 : ℝ), ∀ y : ℝ, δ ≤ 1 - deriv (condMean M) y := by
  have hfS := PosLogConcavePDF.of_standing hS.2.2.2.1 h21.1
  have hfM := posLogConcavePDF_scaledPDF (PosLogConcavePDF.of_standing hS.2.2.2.2 h21.2)
    (neg_ne_zero.mpr hS.2.1.ne')
  have hg_cd : ContDiff ℝ 1 (condMean M) := condMean_eq_condMeanConvPDF hS.2.1 ▸ contDiff_condMeanConvPDF hfS hfM
  have hg_lt1 : ∀ y, deriv (condMean M) y < 1 := fun y =>
    condMean_eq_condMeanConvPDF hS.2.1 ▸ deriv_lt_one_condMeanConvPDF hfS hfM y
  obtain ⟨⟨c₁, hc₁, htop⟩, ⟨c₂, hc₂, hbot⟩⟩ := h37
  let c : ℝ := max c₁ c₂
  have hc : c < 1 := max_lt hc₁ hc₂
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp htop
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp hbot
  let R : ℝ := max (max R₁ (-R₂)) 1
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by dsimp [R]; linarith [le_max_right (max R₁ (-R₂)) 1] : -R ≤ R))
    (contDiff_one_iff_deriv.mp hg_cd).2.continuousOn
  refine ⟨min (1 - c) (1 - deriv (condMean M) m), lt_min (sub_pos.mpr hc) (sub_pos.mpr (hg_lt1 m)), fun y => ?_⟩
  rcases lt_or_ge y (-R) with h1 | h1
  · have hle : y ≤ R₂ := by linarith [le_max_right R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1]
    have := (hR₂ y hle).trans (le_max_right c₁ c₂)
    linarith [min_le_left (1 - c) (1 - deriv (condMean M) m)]
  · rcases lt_or_ge R y with h2 | h2
    · have hge : R₁ ≤ y := by linarith [le_max_left R₁ (-R₂), le_max_left (max R₁ (-R₂)) 1]
      have := (hR₁ y hge).trans (le_max_left c₁ c₂)
      linarith [min_le_left (1 - c) (1 - deriv (condMean M) m)]
    · have hmy : deriv (condMean M) y ≤ deriv (condMean M) m := hm ⟨h1, h2⟩
      linarith [min_le_right (1 - c) (1 - deriv (condMean M) m)]



end LiqProvThm311ExCore

namespace LiqProvThm311Ex


section ClientPrimitives

/-- A price schedule `P : ℝ → ℝ` is continuous with `P 0 = 0` and twice continuously
differentiable on `{0}ᶜ` (`July26.tex:169`). -/
private def IsPriceSchedule (P : ℝ → ℝ) : Prop :=
  Continuous P ∧ P 0 = 0 ∧ ContDiffOn ℝ 2 P ({0}ᶜ)

private theorem isPriceSchedule_def (P : ℝ → ℝ) :
    IsPriceSchedule P = (Continuous P ∧ P 0 = 0 ∧ ContDiffOn ℝ 2 P ({0}ᶜ)) := by
  rfl

private theorem isPriceSchedule_iff {P : ℝ → ℝ} :
    IsPriceSchedule P ↔ Continuous P ∧ P 0 = 0 ∧ ContDiffOn ℝ 2 P ({0}ᶜ) := by
  rw [isPriceSchedule_def]

/-- Every price schedule is continuous on `ℝ`. -/
private theorem IsPriceSchedule.continuous {P : ℝ → ℝ} (hP : IsPriceSchedule P) : Continuous P :=
  (isPriceSchedule_iff.mp hP).1

/-- Every price schedule vanishes at zero. -/
private theorem IsPriceSchedule.map_zero {P : ℝ → ℝ} (hP : IsPriceSchedule P) : P 0 = 0 :=
  (isPriceSchedule_iff.mp hP).2.1

/-- Every price schedule is `C²` on `ℝ \ {0}`. -/
private theorem IsPriceSchedule.contDiffOn {P : ℝ → ℝ} (hP : IsPriceSchedule P) :
    ContDiffOn ℝ 2 P ({0}ᶜ) :=
  (isPriceSchedule_iff.mp hP).2.2

/-- Every price schedule is differentiable at nonzero trade sizes. -/
private theorem IsPriceSchedule.differentiableAt {P : ℝ → ℝ} (hP : IsPriceSchedule P) {n : ℝ}
    (hn : n ≠ 0) : DifferentiableAt ℝ P n :=
  (hP.contDiffOn.differentiableOn (by decide)).differentiableAt
    (isOpen_compl_singleton.mem_nhds hn)

/-- The marginal price `deriv P` is continuous on `ℝ \ {0}`. -/
private theorem IsPriceSchedule.continuousOn_deriv {P : ℝ → ℝ} (hP : IsPriceSchedule P) :
    ContinuousOn (deriv P) ({0}ᶜ) :=
  (hP.contDiffOn.deriv_of_isOpen isOpen_compl_singleton (m := 1) (by decide)).continuousOn

/-- The marginal price `deriv P` is `C¹` on `ℝ \ {0}`. -/
private theorem IsPriceSchedule.contDiffOn_deriv {P : ℝ → ℝ} (hP : IsPriceSchedule P) :
    ContDiffOn ℝ 1 (deriv P) ({0}ᶜ) :=
  hP.contDiffOn.deriv_of_isOpen isOpen_compl_singleton (m := 1) (by decide)

/-- The unnormalized client payoff `\bar J_c^{\bf P}(s, m; {\bf n})` from `eq:client0`. -/
private noncomputable def clientPayoffRaw (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (s m : ℝ)
    (n : Fin K → ℝ) : ℝ :=
  s * (m + ∑ k, n k) - ∑ k, P k (n k) - (γc / 2) * (m + ∑ k, n k) ^ 2

private theorem clientPayoffRaw_def (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (s m : ℝ) (n : Fin K → ℝ) :
    clientPayoffRaw K γc P s m n =
      s * (m + ∑ k, n k) - ∑ k, P k (n k) - (γc / 2) * (m + ∑ k, n k) ^ 2 := by
  rfl

@[simp]
private theorem clientPayoffRaw_apply (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (s m : ℝ) (n : Fin K → ℝ) :
    clientPayoffRaw K γc P s m n =
      s * (m + ∑ k, n k) - ∑ k, P k (n k) - (γc / 2) * (m + ∑ k, n k) ^ 2 := by
  rw [clientPayoffRaw_def]

/-- The normalized client payoff `J_c^{\bf P}(y; {\bf n})` from `eq:client`. -/
private noncomputable def clientPayoff (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ)
    (n : Fin K → ℝ) : ℝ :=
  y * ∑ k, n k - ∑ k, P k (n k) - (γc / 2) * (∑ k, n k) ^ 2

private theorem clientPayoff_def (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) :
    clientPayoff K γc P y n = y * ∑ k, n k - ∑ k, P k (n k) - (γc / 2) * (∑ k, n k) ^ 2 := by
  rfl

@[simp]
private theorem clientPayoff_apply (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) :
    clientPayoff K γc P y n = y * ∑ k, n k - ∑ k, P k (n k) - (γc / 2) * (∑ k, n k) ^ 2 := by
  rw [clientPayoff_def]

/-- Exact algebraic reduction `\bar J_c^{\bf P}(s, m; {\bf n}) = J_c^{\bf P}(s - γ_c m; {\bf n})
+ s m - (γ_c / 2) m^2` via effective type `y = s - γ_c m`. -/
private theorem clientPayoffRaw_eq_clientPayoff_add (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (s m : ℝ)
    (n : Fin K → ℝ) :
    clientPayoffRaw K γc P s m n =
      clientPayoff K γc P (s - γc * m) n + s * m - (γc / 2) * m ^ 2 := by
  simp only [clientPayoffRaw_apply, clientPayoff_apply]
  ring

/-- The symmetric client payoff `J_c^P(y; {\bf n})` when all `K` dealers quote `P`. -/
private noncomputable def clientPayoffSym (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) : ℝ :=
  clientPayoff K γc (fun _ ↦ P) y n

private theorem clientPayoffSym_def (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) :
    clientPayoffSym K γc P y n =
      y * ∑ k, n k - ∑ k, P (n k) - (γc / 2) * (∑ k, n k) ^ 2 := by
  rfl

@[simp]
private theorem clientPayoffSym_apply (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) (n : Fin K → ℝ) :
    clientPayoffSym K γc P y n = y * ∑ k, n k - ∑ k, P (n k) - (γc / 2) * (∑ k, n k) ^ 2 := by
  rw [clientPayoffSym_def]

/-- Reduced scalar objective `H^P(y; n) = K⁻¹ J_c^P(y; n, ..., n)` from `eq:HP`. -/
private noncomputable def clientScalarPayoff (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y n : ℝ) : ℝ :=
  y * n - P n - ((K : ℝ) * γc / 2) * n ^ 2

private theorem clientScalarPayoff_def (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y n : ℝ) :
    clientScalarPayoff K γc P y n = y * n - P n - ((K : ℝ) * γc / 2) * n ^ 2 := by
  rfl

@[simp]
private theorem clientScalarPayoff_apply (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y n : ℝ) :
    clientScalarPayoff K γc P y n = y * n - P n - ((K : ℝ) * γc / 2) * n ^ 2 := by
  rw [clientScalarPayoff_def]

private theorem clientPayoffSym_const (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y n : ℝ) :
    clientPayoffSym K γc P y (fun _ ↦ n) = (K : ℝ) * clientScalarPayoff K γc P y n := by
  simp only [clientPayoffSym_apply, clientScalarPayoff_apply, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  ring

/-- A price schedule `P` is admissible for `K` dealers (`def:adm`) if it is a price schedule and
for every `y ∈ ℝ`, `clientPayoffSym K γc P y` has a unique maximizer on `ℝ^K`. -/
private def IsAdmissible (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) : Prop :=
  IsPriceSchedule P ∧ ∀ y : ℝ, ∃! n : Fin K → ℝ, IsMaxOn (clientPayoffSym K γc P y) univ n

private theorem isAdmissible_def (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) :
    IsAdmissible K γc P =
      (IsPriceSchedule P ∧ ∀ y : ℝ, ∃! n : Fin K → ℝ, IsMaxOn (clientPayoffSym K γc P y) univ n) :=
  by rfl

private theorem isAdmissible_iff {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} :
    IsAdmissible K γc P ↔
      IsPriceSchedule P ∧ ∀ y : ℝ, ∃! n : Fin K → ℝ, IsMaxOn (clientPayoffSym K γc P y) univ n := by
  rw [isAdmissible_def]

private theorem IsAdmissible.isPriceSchedule {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible K γc P) :
    IsPriceSchedule P :=
  (isAdmissible_iff.mp hP).1

/-- The common optimal trade size `n^P(y)` per dealer for an admissible symmetric schedule `P`
(`def:adm`), returning `0` when the hypothesis fails. -/
private noncomputable def optTradeSym (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℝ, IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n)
    then Classical.choose h else 0

private theorem optTradeSym_def (K : ℕ) (γc : ℝ) (P : ℝ → ℝ) (y : ℝ) :
    optTradeSym K γc P y = by
      classical
      exact if h : ∃ n : ℝ, IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n)
        then Classical.choose h else 0 := by
  rfl

private theorem optTradeSym_of_not_exists {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} {y : ℝ}
    (h : ¬ ∃ n : ℝ, IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n)) :
    optTradeSym K γc P y = 0 := by
  classical
  rw [optTradeSym_def, dif_neg h]

/-- Footnote 2 (`def:adm`): if `1 ≤ K` and `IsAdmissible K γc P`, the unique maximizer of
`clientPayoffSym K γc P y` is symmetric `(fun _ ↦ optTradeSym K γc P y)`. -/
private theorem IsAdmissible.isMaxOn_optTradeSym {K : ℕ} (hK : 1 ≤ K) {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible K γc P) (y : ℝ) :
    IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ optTradeSym K γc P y) := by
  classical
  obtain ⟨v, hv_max, hv_uniq⟩ := (isAdmissible_iff.mp hP).2 y
  have hsym : ∀ i j : Fin K, v i = v j := fun i j ↦ by
    let σ := Equiv.swap i j
    have hvσ : IsMaxOn (clientPayoffSym K γc P y) univ (v ∘ σ) := by
      intro u hu
      have heq : clientPayoffSym K γc P y (v ∘ σ) = clientPayoffSym K γc P y v := by
        simp only [clientPayoffSym_apply, Function.comp_apply]
        have hs1 : ∑ k : Fin K, v (σ k) = ∑ k : Fin K, v k :=
          Equiv.sum_comp σ (fun k ↦ v k)
        have hs2 : ∑ k : Fin K, P (v (σ k)) = ∑ k : Fin K, P (v k) :=
          Equiv.sum_comp σ (fun k ↦ P (v k))
        rw [hs1, hs2]
      rw [heq]
      exact hv_max hu
    have hveq : v ∘ σ = v := hv_uniq (v ∘ σ) hvσ
    simpa [σ] using congrFun hveq j
  let k₀ : Fin K := ⟨0, hK⟩
  have hex : ∃ n : ℝ, IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n) := by
    refine ⟨v k₀, ?_⟩
    have hconst : (fun _ : Fin K ↦ v k₀) = v := funext fun j ↦ hsym k₀ j
    simpa only [hconst] using hv_max
  rw [optTradeSym_def, dif_pos hex]
  exact Classical.choose_spec hex

private theorem IsAdmissible.optTradeSym_eq_of_isMaxOn {K : ℕ} (hK : 1 ≤ K) {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible K γc P) {y : ℝ} {v : Fin K → ℝ}
    (hv : IsMaxOn (clientPayoffSym K γc P y) univ v) (k : Fin K) :
    v k = optTradeSym K γc P y := by
  obtain ⟨_, _, huniq⟩ := (isAdmissible_iff.mp hP).2 y
  have hmax := hP.isMaxOn_optTradeSym hK y
  have heq : v = fun _ ↦ optTradeSym K γc P y := (huniq v hv).trans (huniq _ hmax).symm
  exact congrFun heq k

private theorem IsAdmissible.optTradeSym_isMaxOn_scalar {K : ℕ} (hK : 1 ≤ K) {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible K γc P) (y : ℝ) :
    IsMaxOn (clientScalarPayoff K γc P y) univ (optTradeSym K γc P y) := by
  intro n _
  have hmax := hP.isMaxOn_optTradeSym hK y (mem_univ (fun _ ↦ n))
  have hmax' : clientPayoffSym K γc P y (fun _ ↦ n) ≤
      clientPayoffSym K γc P y (fun _ ↦ optTradeSym K γc P y) := hmax
  rw [clientPayoffSym_const, clientPayoffSym_const] at hmax'
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  exact (mul_le_mul_iff_right₀ hKpos).mp hmax'

private theorem IsAdmissible.optTradeSym_unique_scalar {K : ℕ} (hK : 1 ≤ K) {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible K γc P) {y n : ℝ}
    (hn : IsMaxOn (clientScalarPayoff K γc P y) univ n) :
    n = optTradeSym K γc P y := by
  by_contra hne
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hn_sym : IsMaxOn (clientPayoffSym K γc P y) univ (fun _ ↦ n) := by
    intro v _
    have h1 : clientPayoffSym K γc P y v ≤ clientPayoffSym K γc P y (fun _ ↦ optTradeSym K γc P y) :=
      hP.isMaxOn_optTradeSym hK y (mem_univ v)
    refine h1.trans ?_
    change clientPayoffSym K γc P y (fun _ ↦ optTradeSym K γc P y) ≤
      clientPayoffSym K γc P y (fun _ ↦ n)
    rw [clientPayoffSym_const, clientPayoffSym_const]
    exact mul_le_mul_of_nonneg_left (hn (mem_univ (optTradeSym K γc P y))) hKpos.le
  exact hne (hP.optTradeSym_eq_of_isMaxOn hK hn_sym ⟨0, hK⟩)

/-- Admissible schedules `P_1, ..., P_K` for `K ≥ 2` dealers are compatible (`Def 2.7`) if each
`P_k` is admissible and `clientPayoff K γc P y` admits a maximizer for some `y ∈ ℝ`. -/
private def AreCompatible (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) : Prop :=
  (∀ k : Fin K, IsAdmissible K γc (P k)) ∧
    ∃ y : ℝ, ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n

private theorem areCompatible_def (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) :
    AreCompatible K γc P = ((∀ k : Fin K, IsAdmissible K γc (P k)) ∧
      ∃ y : ℝ, ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n) := by
  rfl

private theorem areCompatible_iff {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} :
    AreCompatible K γc P ↔ (∀ k : Fin K, IsAdmissible K γc (P k)) ∧
      ∃ y : ℝ, ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n := by
  rw [areCompatible_def]

/-- Heterogeneous client optimal response `n_k^{\bf P}(y)` from Theorem `\label{thm:schedules het}`,
returning `0` if no maximizer exists at `y`. -/
private noncomputable def optTradeHet (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) (k : Fin K) : ℝ := by
  classical
  exact if h : ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n
    then Classical.choose h k else 0

private theorem optTradeHet_def (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) (k : Fin K) :
    optTradeHet K γc P y k = by
      classical
      exact if h : ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n
        then Classical.choose h k else 0 := by
  rfl

private theorem optTradeHet_isMaxOn {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} {y : ℝ}
    (h : ∃ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n) :
    IsMaxOn (clientPayoff K γc P y) univ (optTradeHet K γc P y) := by
  classical
  have hfun : optTradeHet K γc P y = Classical.choose h := funext fun k ↦ by
    rw [optTradeHet_def, dif_pos h]
  rw [hfun]
  exact Classical.choose_spec h

/-- Limiting left marginal price `\ell_k = \lim_{n → -∞} P'_k(n)` in `EReal` (`eq:lr`).
Defined via `sInf` on `((fun n ↦ (deriv P n : EReal)) '' Iio 0)` so it avoids `limUnder` junk
when `deriv P` is monotone. -/
private noncomputable def leftSlopeLim (P : ℝ → ℝ) : EReal :=
  sInf ((fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) '' Set.Iio 0)

private theorem leftSlopeLim_def (P : ℝ → ℝ) :
    leftSlopeLim P = sInf ((fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) '' Set.Iio 0) := by
  rfl

/-- Limiting right marginal price `r_k = \lim_{n → ∞} P'_k(n)` in `EReal` (`eq:lr`). -/
private noncomputable def rightSlopeLim (P : ℝ → ℝ) : EReal :=
  sSup ((fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) '' Set.Ioi 0)

private theorem rightSlopeLim_def (P : ℝ → ℝ) :
    rightSlopeLim P = sSup ((fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) '' Set.Ioi 0) := by
  rfl

end ClientPrimitives

/-- Cumulative distribution function `F(x) = ∫_{-∞}^x f(y) dy` (`July26.tex:197`). -/
private noncomputable def effCDF (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, f y

private theorem effCDF_def (f : ℝ → ℝ) (x : ℝ) : effCDF f x = ∫ y in Set.Iic x, f y := by
  rfl

/-- Survival function `\ol F(x) = ∫_x^∞ f(y) dy` (`July26.tex:197`). -/
private noncomputable def effSurvival (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ioi x, f y

private theorem effSurvival_def (f : ℝ → ℝ) (x : ℝ) : effSurvival f x = ∫ y in Set.Ioi x, f y := by
  rfl

/-- Extended-real Lebesgue integral obeying the convention of Footnote 5 (`July26.tex:281`): equals
`∫ φ` when `Integrable φ`, `⊥` (`-∞`) when `φ⁺` is integrable and `φ⁻` is not, and `⊤` when
`φ⁺` fails to be integrable. -/
private noncomputable def payoffEReal (φ : ℝ → ℝ) : EReal := by
  classical
  exact if Integrable φ volume then (∫ y, φ y : ℝ)
    else if Integrable (fun y ↦ max (φ y) 0) volume then ⊥ else ⊤

private theorem payoffEReal_def (φ : ℝ → ℝ) :
    payoffEReal φ = by
      classical
      exact if Integrable φ volume then (∫ y, φ y : ℝ)
        else if Integrable (fun y ↦ max (φ y) 0) volume then ⊥ else ⊤ := by
  rfl

private theorem payoffEReal_of_integrable {φ : ℝ → ℝ} (hφ : Integrable φ volume) :
    payoffEReal φ = (∫ y, φ y : ℝ) := by
  classical
  rw [payoffEReal_def]
  split_ifs
  rfl

private theorem payoffEReal_of_not_integrable_of_posPart {φ : ℝ → ℝ} (hφ : ¬ Integrable φ volume)
    (hpos : Integrable (fun y ↦ max (φ y) 0) volume) :
    payoffEReal φ = ⊥ := by
  classical
  rw [payoffEReal_def]
  split_ifs
  rfl

/-- Monopolistic dealer's objective `J_d(P)` (`eq:mon`, `July26.tex:281-286`). -/
private noncomputable def dealerPayoffMon (γc γd : ℝ) (f g P : ℝ → ℝ) : EReal :=
  payoffEReal (fun y ↦
    let n := optTradeSym 1 γc P y
    (P n - g y * n - (γd / 2) * n ^ 2) * f y)

private theorem dealerPayoffMon_def (γc γd : ℝ) (f g P : ℝ → ℝ) :
    dealerPayoffMon γc γd f g P = payoffEReal (fun y ↦
      let n := optTradeSym 1 γc P y
      (P n - g y * n - (γd / 2) * n ^ 2) * f y) := by
  rfl

/-- Dealer 1's oligopolistic objective `J_d^P(P_1)` when dealers `2, ..., K` quote `P`
(`July26.tex:372`). -/
private noncomputable def dealerPayoffOli (K : ℕ) (γc γd : ℝ) (f g P P1 : ℝ → ℝ) : EReal :=
  payoffEReal (fun y ↦
    if hK : 0 < K then
      let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) y ⟨0, hK⟩
      (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y
    else 0)

private theorem dealerPayoffOli_def (K : ℕ) (γc γd : ℝ) (f g P P1 : ℝ → ℝ) :
    dealerPayoffOli K γc γd f g P P1 = payoffEReal (fun y ↦
      if hK : 0 < K then
        let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) y ⟨0, hK⟩
        (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y
      else 0) := by
  rfl

/-- Symmetric Nash equilibrium predicate (`July26.tex:368`): `P` is admissible for `K` dealers and
no unilateral compatible deviation `P_1` yields strictly higher expected payoff for dealer 1. -/
private def IsSymmetricNashEquilibrium (K : ℕ) (γc γd : ℝ) (f g P : ℝ → ℝ) : Prop :=
  IsAdmissible K γc P ∧ ∀ P1 : ℝ → ℝ,
    AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) →
    dealerPayoffOli K γc γd f g P P1 ≤ dealerPayoffOli K γc γd f g P P

private theorem isSymmetricNashEquilibrium_def (K : ℕ) (γc γd : ℝ) (f g P : ℝ → ℝ) :
    IsSymmetricNashEquilibrium K γc γd f g P = (IsAdmissible K γc P ∧ ∀ P1 : ℝ → ℝ,
      AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) →
      dealerPayoffOli K γc γd f g P P1 ≤ dealerPayoffOli K γc γd f g P P) := by
  rfl

private theorem isSymmetricNashEquilibrium_iff {K : ℕ} {γc γd : ℝ} {f g P : ℝ → ℝ} :
    IsSymmetricNashEquilibrium K γc γd f g P ↔ IsAdmissible K γc P ∧ ∀ P1 : ℝ → ℝ,
      AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else P) →
      dealerPayoffOli K γc γd f g P P1 ≤ dealerPayoffOli K γc γd f g P P := by
  rw [isSymmetricNashEquilibrium_def]


section EquilibriumODEAndAssumptions

/-- Numerator `A(n, z) = (γ_d + K γ_c) n - (z + K γ_c n - g(z + K γ_c n))` in the oligopoly
ODE (`July26.tex:969`). -/
private noncomputable def odeNumA (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) : ℝ :=
  γd * n - z + g (z + (K : ℝ) * γc * n)

private theorem odeNumA_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) :
    odeNumA K γc γd g n z = γd * n - z + g (z + (K : ℝ) * γc * n) := by
  rfl

@[simp]
private theorem odeNumA_apply (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) :
    odeNumA K γc γd g n z = γd * n - z + g (z + (K : ℝ) * γc * n) := by
  rw [odeNumA_def]

/-- Left denominator `B_-(n, z) = (F/f)(z + K γ_c n) - A(n, z)` for `n < 0`
(`July26.tex:970, 986`). -/
private noncomputable def odeDenMinus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) : ℝ :=
  effCDF f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n) - odeNumA K γc γd g n z

private theorem odeDenMinus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenMinus K γc γd f g n z =
      effCDF f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n) - odeNumA K γc γd g n z := by
  rfl

/-- Right denominator `B_+(n, z) = -(\ol F/f)(z + K γ_c n) - A(n, z)` for `n > 0`
(`July26.tex:971, 986`). -/
private noncomputable def odeDenPlus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) : ℝ :=
  -(effSurvival f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n)) - odeNumA K γc γd g n z

private theorem odeDenPlus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenPlus K γc γd f g n z =
      -(effSurvival f (z + (K : ℝ) * γc * n) / f (z + (K : ℝ) * γc * n)) -
        odeNumA K γc γd g n z := by
  rfl

/-- Solution predicate for the oligopoly equilibrium ODE `\label{eq:lem:dealer:oli:unique:ODE}`:
`p : ℝ → ℝ` is strictly increasing on `{0}ᶜ`, continuously differentiable on `{0}ᶜ`, satisfies
the nonvanishing denominator condition and the ODE on `(-∞, 0)` and `(0, ∞)`. -/
private def IsOligopolyODESol (K : ℕ) (γc γd : ℝ) (f g p : ℝ → ℝ) : Prop :=
  StrictMonoOn p ({0}ᶜ) ∧ ContDiffOn ℝ 1 p ({0}ᶜ) ∧
    (∀ n < 0, odeDenMinus K γc γd f g n (p n) ≠ 0 ∧
      deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
        odeDenMinus K γc γd f g n (p n)) ∧
    (∀ n > 0, odeDenPlus K γc γd f g n (p n) ≠ 0 ∧
      deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
        odeDenPlus K γc γd f g n (p n))

private theorem isOligopolyODESol_def (K : ℕ) (γc γd : ℝ) (f g p : ℝ → ℝ) :
    IsOligopolyODESol K γc γd f g p =
      (StrictMonoOn p ({0}ᶜ) ∧ ContDiffOn ℝ 1 p ({0}ᶜ) ∧
        (∀ n < 0, odeDenMinus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenMinus K γc γd f g n (p n)) ∧
        (∀ n > 0, odeDenPlus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenPlus K γc γd f g n (p n))) := by
  rfl

private theorem isOligopolyODESol_iff {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} :
    IsOligopolyODESol K γc γd f g p ↔
      StrictMonoOn p ({0}ᶜ) ∧ ContDiffOn ℝ 1 p ({0}ᶜ) ∧
        (∀ n < 0, odeDenMinus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenMinus K γc γd f g n (p n)) ∧
        (∀ n > 0, odeDenPlus K γc γd f g n (p n) ≠ 0 ∧
          deriv p n = ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
            odeDenPlus K γc γd f g n (p n)) := by
  rw [isOligopolyODESol_def]

/-- Assumption `\label{ass:g}` (`Ass B.1`): `g` is `C¹` and has linear growth. -/
private def AssG (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ ∃ C > 0, ∀ y : ℝ, |g y| ≤ C * (1 + |y|)

private theorem assG_def (g : ℝ → ℝ) :
    AssG g = (ContDiff ℝ 1 g ∧ ∃ C > 0, ∀ y : ℝ, |g y| ≤ C * (1 + |y|)) := by
  rfl

private theorem assG_iff {g : ℝ → ℝ} :
    AssG g ↔ ContDiff ℝ 1 g ∧ ∃ C > 0, ∀ y : ℝ, |g y| ≤ C * (1 + |y|) := by
  rw [assG_def]

/-- Literal source formulation of Assumption `\label{ass:mon}` (`Ass B.2`, omitting the `±∞`
coercivity hypotheses; see `README.md`). -/
private def AssMonLiteral (f g : ℝ → ℝ) : Prop :=
  (∀ y : ℝ, 0 < f y) ∧ Continuous f ∧ Integrable f volume ∧ (∫ y, f y = 1) ∧
    Integrable (fun y ↦ y ^ 2 * f y) volume ∧
    let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0}
    let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}
    (ContDiffOn ℝ 1 (fun y ↦ effCDF f y / f y + y - g y) (Set.Iio yMinus) ∧
      (∀ y < yMinus, 0 < deriv (fun u ↦ effCDF f u / f u + u - g u) y) ∧
      (∀ y ≥ yMinus, 0 ≤ effCDF f y / f y + y - g y)) ∧
    (ContDiffOn ℝ 1 (fun y ↦ -(effSurvival f y / f y) + y - g y) (Set.Ioi yPlus) ∧
      (∀ y > yPlus, 0 < deriv (fun u ↦ -(effSurvival f u / f u) + u - g u) y) ∧
      (∀ y ≤ yPlus, -(effSurvival f y / f y) + y - g y ≤ 0))

private theorem assMonLiteral_def (f g : ℝ → ℝ) :
    AssMonLiteral f g =
      ((∀ y : ℝ, 0 < f y) ∧ Continuous f ∧ Integrable f volume ∧ (∫ y, f y = 1) ∧
        Integrable (fun y ↦ y ^ 2 * f y) volume ∧
        let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0}
        let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}
        (ContDiffOn ℝ 1 (fun y ↦ effCDF f y / f y + y - g y) (Set.Iio yMinus) ∧
          (∀ y < yMinus, 0 < deriv (fun u ↦ effCDF f u / f u + u - g u) y) ∧
          (∀ y ≥ yMinus, 0 ≤ effCDF f y / f y + y - g y)) ∧
        (ContDiffOn ℝ 1 (fun y ↦ -(effSurvival f y / f y) + y - g y) (Set.Ioi yPlus) ∧
          (∀ y > yPlus, 0 < deriv (fun u ↦ -(effSurvival f u / f u) + u - g u) y) ∧
          (∀ y ≤ yPlus, -(effSurvival f y / f y) + y - g y ≤ 0))) := by
  rfl

/-- Repaired Assumption `\label{ass:mon}` (`Ass B.2`): requires existence of roots `y_-`, `y_+`
and unboundedness `→ -∞` at `-∞`, `→ +∞` at `+∞` in addition to `AssMonLiteral` (holding
automatically under `AssType` + `AssGOli`). -/
private def AssMon (f g : ℝ → ℝ) : Prop :=
  AssMonLiteral f g ∧
    {y : ℝ | effCDF f y / f y + y - g y = 0}.Nonempty ∧
    {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}.Nonempty ∧
    Tendsto (fun y ↦ effCDF f y / f y + y - g y) atBot atBot ∧
    Tendsto (fun y ↦ -(effSurvival f y / f y) + y - g y) atTop atTop

private theorem assMon_def (f g : ℝ → ℝ) :
    AssMon f g = (AssMonLiteral f g ∧
      {y : ℝ | effCDF f y / f y + y - g y = 0}.Nonempty ∧
      {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}.Nonempty ∧
      Tendsto (fun y ↦ effCDF f y / f y + y - g y) atBot atBot ∧
      Tendsto (fun y ↦ -(effSurvival f y / f y) + y - g y) atTop atTop) := by
  rfl

end EquilibriumODEAndAssumptions


section LocalToGlobalStrictMono

/-- **Lemma C.1 (`\label{lem:increasing}`, `July26.tex:1350-1365`)**: if `s ⊆ ℝ` is order-connected
and every `x ∈ s` admits a neighborhood on which `f y < f x` for `y < x` and `f x < f y` for
`x < y`, then `f` is strictly increasing on `s`. -/
private theorem strictMonoOn_of_local {s : Set ℝ} (hs_ord : s.OrdConnected) {f : ℝ → ℝ}
    (hloc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, (∀ y ∈ U, y < x → f y < f x) ∧ (∀ y ∈ U, x < y → f x < f y)) :
    StrictMonoOn f s := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra! hge
  have hIcc : Icc x₁ x₂ ⊆ s := hs_ord.out hx₁ hx₂
  have hx₀ : ∃ x₀ ∈ Ioo x₁ x₂, f x₂ < f x₀ := by
    obtain ⟨U₁, hU₁, _, hgtU₁⟩ := hloc x₁ hx₁
    obtain ⟨r₁, hr₁, hrU₁⟩ := Metric.mem_nhds_iff.mp hU₁
    let z := min ((x₁ + x₂) / 2) (x₁ + r₁ / 2)
    have hz1 : x₁ < z := lt_min (by linarith) (by linarith)
    have hz2 : z < x₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hzU₁ : z ∈ U₁ := hrU₁ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz1)]
      have : z ≤ x₁ + r₁ / 2 := min_le_right _ _
      linarith)
    exact ⟨z, ⟨hz1, hz2⟩, hge.trans_lt (hgtU₁ z hzU₁ hz1)⟩
  obtain ⟨x₀, hx₀_mem, hx₀_gt⟩ := hx₀
  let S : Set ℝ := {x ∈ Icc x₁ x₂ | f x₂ < f x}
  have hS_ne : S.Nonempty := ⟨x₀, ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩, hx₀_gt⟩
  have hS_bdd : BddAbove S := ⟨x₂, fun _ hx ↦ hx.1.2⟩
  let xs : ℝ := sSup S
  have hxs_ge : x₁ ≤ xs :=
    hx₀_mem.1.le.trans (le_csSup hS_bdd ⟨⟨hx₀_mem.1.le, hx₀_mem.2.le⟩, hx₀_gt⟩)
  have hxs_le : xs ≤ x₂ := csSup_le hS_ne fun _ hx ↦ hx.1.2
  have hxs_s : xs ∈ s := hIcc ⟨hxs_ge, hxs_le⟩
  obtain ⟨Us, hUs, hltUs, hgtUs⟩ := hloc xs hxs_s
  obtain ⟨rs, hrs, hrsUs⟩ := Metric.mem_nhds_iff.mp hUs
  have hxs_lt : xs < x₂ := by
    by_contra! heq
    have hxs_eq : xs = x₂ := le_antisymm hxs_le heq
    rw [hxs_eq] at hltUs hrsUs
    obtain ⟨y, hyS, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne
      (by linarith [hxs_eq] : x₂ - rs / 2 < xs)
    rcases eq_or_lt_of_le hyS.1.2 with rfl | hy2
    · exact hyS.2.false
    · have hyUs : y ∈ Us := hrsUs (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy2)]
        linarith)
      linarith [hltUs y hyUs hy2, hyS.2]
  have hfx2_lt_fxs : f x₂ < f xs := by
    by_cases hxs_mem : xs ∈ S
    · exact hxs_mem.2
    · obtain ⟨y, hyS, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : xs - rs < xs)
      have hy_lt : y < xs := lt_of_le_of_ne (le_csSup hS_bdd hyS) (fun h ↦ hxs_mem (h ▸ hyS))
      have hyUs : y ∈ Us := hrsUs (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
        linarith)
      exact hyS.2.trans (hltUs y hyUs hy_lt)
  let z := min ((xs + x₂) / 2) (xs + rs / 2)
  have hz1 : xs < z := lt_min (by linarith) (by linarith)
  have hz2 : z < x₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hzUs : z ∈ Us := hrsUs (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz1)]
    have : z ≤ xs + rs / 2 := min_le_right _ _
    linarith)
  have hzS : z ∈ S := ⟨⟨hxs_ge.trans hz1.le, hz2.le⟩, hfx2_lt_fxs.trans (hgtUs z hzUs hz1)⟩
  linarith [le_csSup hS_bdd hzS]

end LocalToGlobalStrictMono

section NowhereDenseAndPerturbation

/-- **Lemma C.3(a) (`\label{lem:nowhere dense}`, `July26.tex:1389-1401`)**: a `C¹` function `f`
on an open interval `s` (`IsOpen s`, `s.OrdConnected`) is strictly increasing on `s` iff
`0 ≤ deriv f x` for all `x ∈ s` and `{x ∈ s | deriv f x = 0}` is nowhere dense. -/
private theorem strictMonoOn_iff_nonneg_isNowhereDense_deriv_zero {s : Set ℝ} (hs_open : IsOpen s)
    (hs_ord : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f s) :
    StrictMonoOn f s ↔
      (∀ x ∈ s, 0 ≤ deriv f x) ∧ IsNowhereDense {x ∈ s | deriv f x = 0} := by
  have hderiv : ∀ x ∈ s, HasDerivAt f (deriv f x) x := fun x hx ↦
    ((hf.differentiableOn one_ne_zero).differentiableAt (hs_open.mem_nhds hx)).hasDerivAt
  have hcont_d : ContinuousOn (deriv f) s :=
    (hf.continuousOn_derivWithin (hs_open.uniqueDiffOn) le_rfl).congr fun x hx ↦
      (derivWithin_of_isOpen hs_open hx).symm
  constructor
  · intro hsm
    have hmono : MonotoneOn f s := fun _ hx _ hy hxy ↦ hsm.monotoneOn hx hy hxy
    have hnn : ∀ x ∈ s, 0 ≤ deriv f x := fun x hx ↦ by
      rw [← derivWithin_of_isOpen hs_open hx]
      exact hmono.derivWithin_nonneg
    refine ⟨hnn, ?_⟩
    rw [IsNowhereDense]
    by_contra hne
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hopen : IsOpen (interior (closure {x ∈ s | deriv f x = 0})) := isOpen_interior
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen u hu
    obtain ⟨x₀, hx₀_s, hx₀_dist⟩ := Metric.mem_closure_iff.mp (interior_subset hu) r hr
    have hint_s : (s ∩ Metric.ball u r).Nonempty :=
      ⟨x₀, hx₀_s.1, by rwa [Metric.mem_ball, dist_comm]⟩
    obtain ⟨c, hc⟩ := hint_s
    have hopen_c : IsOpen (s ∩ Metric.ball u r) := hs_open.inter Metric.isOpen_ball
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_c c hc
    have hIcc_ball : Icc c (c + δ / 2) ⊆ Metric.ball c δ := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
    have hIcc_s : Icc c (c + δ / 2) ⊆ s := fun y hy ↦ (hδ_sub (hIcc_ball hy)).1
    have hIcc_closure : Icc c (c + δ / 2) ⊆ closure {x ∈ s | deriv f x = 0} := fun y hy ↦
      interior_subset (hr_sub (hδ_sub (hIcc_ball hy)).2)
    have hzero_Icc : ∀ y ∈ Icc c (c + δ / 2), deriv f y = 0 := fun y hy ↦ by
      have hclos : y ∈ closure {x ∈ s | deriv f x = 0} := hIcc_closure hy
      have hcont_at : ContinuousWithinAt (deriv f) s y := hcont_d y (hIcc_s hy)
      have hcl_nhd : ∀ ε > 0, ∃ z ∈ s, dist z y < ε ∧ deriv f z = 0 := fun ε hε ↦ by
        obtain ⟨z, hz1, hz2⟩ := Metric.mem_closure_iff.mp hclos ε hε
        exact ⟨z, hz1.1, dist_comm y z ▸ hz2, hz1.2⟩
      by_contra hne0
      obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_at |deriv f y|
        (abs_pos.mpr hne0)
      obtain ⟨z, hzs, hzy, hdz⟩ := hcl_nhd η hη
      have hdiff := hη_ball hzs hzy
      rw [hdz, Real.dist_eq, zero_sub, abs_neg] at hdiff
      exact hdiff.false
    have hf_const : f (c + δ / 2) = f c := by
      have hdiff_on : ∀ y ∈ Icc c (c + δ / 2), HasDerivWithinAt f 0 (Icc c (c + δ / 2)) y :=
        fun y hy ↦ (hzero_Icc y hy ▸ hderiv y (hIcc_s hy)).hasDerivWithinAt
      exact Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc c (c + δ / 2))
        (fun y hy ↦ (hdiff_on y hy).differentiableWithinAt) (fun y hy ↦ by
          rw [HasFDerivWithinAt.fderivWithin ((hdiff_on y hy).hasFDerivWithinAt)
            (uniqueDiffOn_Icc (by linarith) y hy)]
          ext; simp)
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    have hlt : f c < f (c + δ / 2) :=
      hsm (hIcc_s ⟨le_rfl, by linarith⟩) (hIcc_s ⟨by linarith, le_rfl⟩) (by linarith)
    linarith
  · rintro ⟨hnn, hnd⟩
    have hmono : MonotoneOn f s :=
      monotoneOn_of_deriv_nonneg hs_ord.convex (hf.continuousOn)
        (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ hnn x (interior_subset hx))
    intro x₁ hx₁ x₂ hx₂ hlt
    refine lt_of_le_of_ne (hmono hx₁ hx₂ hlt.le) fun heq ↦ ?_
    have hIcc : Icc x₁ x₂ ⊆ s := hs_ord.out hx₁ hx₂
    have hconst : ∀ y ∈ Icc x₁ x₂, f y = f x₁ := fun y hy ↦
      le_antisymm (heq ▸ hmono (hIcc hy) hx₂ hy.2) (hmono hx₁ (hIcc hy) hy.1)
    have hIoo_sub : Ioo x₁ x₂ ⊆ {x ∈ s | deriv f x = 0} := fun y hy ↦ by
      refine ⟨hIcc (Ioo_subset_Icc_self hy), ?_⟩
      have hcon : (fun z ↦ f z) =ᶠ[𝓝 y] (fun _ ↦ f x₁) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
          hconst z (Ioo_subset_Icc_self hz)
      rw [hcon.deriv_eq, deriv_const]
    have hne_int : (interior (closure {x ∈ s | deriv f x = 0})).Nonempty :=
      ⟨(x₁ + x₂) / 2, interior_mono (hIoo_sub.trans subset_closure) (by
        rw [isOpen_Ioo.interior_eq]; exact ⟨by linarith, by linarith⟩)⟩
    rw [IsNowhereDense] at hnd
    exact (Set.nonempty_iff_ne_empty.mp hne_int) hnd

/-- **Lemma C.3(b) (`\label{lem:nowhere dense}`, `July26.tex:1392-1411`)**: for a strictly
increasing `C¹` function `f` on an open interval `s`, a compact `K ⊆ {x ∈ s | 0 < deriv f x}`, and
any `C¹` function `g` on `s` vanishing off `K`, there exists `ε' > 0` such that `f + ε • g` is
strictly increasing on `s` for all `|ε| ≤ ε'`. -/
private theorem strictMonoOn_add_smul_of_compact_subset {s : Set ℝ} (hs_open : IsOpen s)
    (hs_ord : s.OrdConnected) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f s) (hf_mono : StrictMonoOn f s)
    (hg : ContDiffOn ℝ 1 g s) {K : Set ℝ} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ {x ∈ s | 0 < deriv f x}) (hg_supp : ∀ x ∈ s \ K, g x = 0) :
    ∃ ε' > (0 : ℝ), ∀ ε ∈ Icc (-ε') ε', StrictMonoOn (fun x ↦ f x + ε * g x) s := by
  have hKs : K ⊆ s := fun x hx ↦ (hK_sub hx).1
  have hf_cont_d : ContinuousOn (deriv f) s :=
    (hf.continuousOn_derivWithin hs_open.uniqueDiffOn le_rfl).congr fun x hx ↦
      (derivWithin_of_isOpen hs_open hx).symm
  have hg_cont_d : ContinuousOn (deriv g) s :=
    (hg.continuousOn_derivWithin hs_open.uniqueDiffOn le_rfl).congr fun x hx ↦
      (derivWithin_of_isOpen hs_open hx).symm
  have hg_deriv_zero : ∀ x ∈ s \ K, deriv g x = 0 := fun x hx ↦ by
    have hU : s ∩ Kᶜ ∈ 𝓝 x := (hs_open.inter hK_comp.isClosed.isOpen_compl).mem_nhds hx
    have hcon : g =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hU fun y hy ↦ hg_supp y hy
    rw [hcon.deriv_eq]
    exact deriv_const x 0
  by_cases hK_ne : K.Nonempty
  · obtain ⟨x₁, hx₁, hx₁_min⟩ := hK_comp.exists_isMinOn hK_ne (hf_cont_d.mono hKs)
    obtain ⟨x₂, hx₂, hx₂_max⟩ := hK_comp.exists_isMaxOn hK_ne
      ((continuous_abs.comp_continuousOn hg_cont_d).mono hKs)
    set c₁ : ℝ := deriv f x₁
    set c₂ : ℝ := |deriv g x₂|
    have hc₁ : 0 < c₁ := (hK_sub hx₁).2
    have hc₂ : 0 ≤ c₂ := abs_nonneg _
    set ε' : ℝ := c₁ / (c₂ + 1)
    have hε' : 0 < ε' := div_pos hc₁ (by linarith)
    refine ⟨ε', hε', fun ε hε ↦ ?_⟩
    have hcomb_c1 : ContDiffOn ℝ 1 (fun x ↦ f x + ε * g x) s :=
      hf.add (contDiffOn_const.mul hg)
    have hderiv_eq : ∀ x ∈ s, deriv (fun t ↦ f t + ε * g t) x = deriv f x + ε * deriv g x :=
      fun x hx ↦ by
        have hdf := ((hf.differentiableOn one_ne_zero).differentiableAt (hs_open.mem_nhds hx))
        have hdg := ((hg.differentiableOn one_ne_zero).differentiableAt (hs_open.mem_nhds hx))
        exact (hdf.hasDerivAt.add (hdg.hasDerivAt.const_mul ε)).deriv
    have hnd_f := (strictMonoOn_iff_nonneg_isNowhereDense_deriv_zero hs_open hs_ord hf).mp hf_mono
    refine (strictMonoOn_iff_nonneg_isNowhereDense_deriv_zero hs_open hs_ord hcomb_c1).mpr ⟨?_, ?_⟩
    · intro x hx
      rw [hderiv_eq x hx]
      by_cases hxK : x ∈ K
      · have hfx : c₁ ≤ deriv f x := hx₁_min hxK
        have hgx : |deriv g x| ≤ c₂ := hx₂_max hxK
        have hε_abs : |ε| ≤ c₁ / (c₂ + 1) := abs_le.mpr hε
        have hbound : |ε * deriv g x| < c₁ := by
          rw [abs_mul]
          calc |ε| * |deriv g x| ≤ (c₁ / (c₂ + 1)) * c₂ :=
                mul_le_mul hε_abs hgx (abs_nonneg _) (by positivity)
            _ < c₁ := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
                nlinarith
        linarith [(abs_lt.mp hbound).1]
      · rw [hg_deriv_zero x ⟨hx, hxK⟩, mul_zero, add_zero]
        exact hnd_f.1 x hx
    · have hsub_eq : {x ∈ s | deriv (fun t ↦ f t + ε * g t) x = 0} =
          {x ∈ s | deriv f x = 0} := by
        ext x; simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨hx, hdx⟩
          rw [hderiv_eq x hx] at hdx
          by_cases hxK : x ∈ K
          · exfalso
            have hfx : c₁ ≤ deriv f x := hx₁_min hxK
            have hgx : |deriv g x| ≤ c₂ := hx₂_max hxK
            have hε_abs : |ε| ≤ c₁ / (c₂ + 1) := abs_le.mpr hε
            have hbound : |ε * deriv g x| < c₁ := by
              rw [abs_mul]
              calc |ε| * |deriv g x| ≤ (c₁ / (c₂ + 1)) * c₂ :=
                    mul_le_mul hε_abs hgx (abs_nonneg _) (by positivity)
                _ < c₁ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
            linarith [(abs_lt.mp hbound).1]
          · rw [hg_deriv_zero x ⟨hx, hxK⟩, mul_zero, add_zero] at hdx
            exact ⟨hx, hdx⟩
        · rintro ⟨hx, hfx⟩
          refine ⟨hx, ?_⟩
          rw [hderiv_eq x hx, hfx, zero_add]
          have hxK : x ∉ K := fun hmem ↦ (hK_sub hmem).2.ne' hfx
          rw [hg_deriv_zero x ⟨hx, hxK⟩, mul_zero]
      rw [hsub_eq]
      exact hnd_f.2
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨1, zero_lt_one, fun ε _ ↦ ?_⟩
    have heq : EqOn (fun x ↦ f x + ε * g x) f s := fun x hx ↦ by
      dsimp only
      rw [hg_supp x ⟨hx, by simp [hK_ne]⟩, mul_zero, add_zero]
    exact fun x₁ hx₁ x₂ hx₂ hlt ↦ by rw [heq hx₁, heq hx₂]; exact hf_mono hx₁ hx₂ hlt

end NowhereDenseAndPerturbation

section IntegrationByParts

private lemma setIntegral_Ioc_mul_survival_eq_fubini {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ici 0)) (hg_loc : LocallyIntegrableOn g (Ici 0))
    {y : ℝ} (hy : 0 ≤ y) :
    (∫ x in (0 : ℝ)..y, g x * ∫ t in Ioi x, f t) =
      (∫ t in (0 : ℝ)..y, (∫ u in (0 : ℝ)..t, g u) * f t) +
        (∫ u in (0 : ℝ)..y, g u) * ∫ t in Ioi y, f t := by
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hg_y : IntegrableOn g (Ioc 0 y) :=
    (hg_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hf_y : IntegrableOn f (Ioc 0 y) := hf_int.mono_set fun _ h ↦ h.1.le
  have hFy_int : IntegrableOn (fun x ↦ g x * ∫ t in Ioi y, f t) (Ioc 0 y) :=
    hg_y.mul_const _
  have hsplit_x : ∀ x ∈ Ioc (0 : ℝ) y,
      (∫ t in Ioi x, f t) = (∫ t in Ioc x y, f t) + ∫ t in Ioi y, f t := fun x hx ↦ by
    have hunion : Ioi x = Ioc x y ∪ Ioi y := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun ht ↦ (le_or_gt t y).imp (fun h ↦ ⟨ht, h⟩) id,
        fun h ↦ h.elim And.left (hx.2.trans_lt ·)⟩
    have hdisj : Disjoint (Ioc x y) (Ioi y) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hf_int.mono_set fun _ h ↦ hx.1.le.trans h.1.le) (hf_int.mono_set (Ioi_subset_Ici hy))]
  have hprod_int : Integrable (Function.uncurry fun x t : ℝ ↦
      if x < t then g x * f t else 0) ((volume.restrict (Ioc 0 y)).prod
        (volume.restrict (Ioc 0 y))) := by
    have hmul : Integrable (fun p : ℝ × ℝ ↦ g p.1 * f p.2)
        ((volume.restrict (Ioc 0 y)).prod (volume.restrict (Ioc 0 y))) :=
      hg_y.integrable.mul_prod hf_y.integrable
    exact hmul.indicator (measurableSet_lt measurable_fst measurable_snd) |>.congr
      (ae_of_all _ fun p ↦ by simp [Set.indicator, Function.uncurry])
  have htri_swap := integral_integral_swap hprod_int
  have hL : (∫ x in Ioc 0 y, ∫ t in Ioc 0 y, if x < t then g x * f t else 0) =
      ∫ x in Ioc 0 y, g x * ∫ t in Ioc x y, f t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have heq : (fun t ↦ if x < t then g x * f t else 0) =
        (Ioi x).indicator (fun t ↦ g x * f t) := by
      ext t; by_cases h : x < t <;> simp [Set.indicator, h]
    rw [heq, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hx.1.le,
      MeasureTheory.integral_const_mul]
  have hR : (∫ t in Ioc 0 y, ∫ x in Ioc 0 y, if x < t then g x * f t else 0) =
      ∫ t in Ioc 0 y, G t * f t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have heq : (fun x ↦ if x < t then g x * f t else 0) =
        (Iio t).indicator (fun x ↦ g x * f t) := by
      ext x; by_cases h : x < t <;> simp [Set.indicator, h]
    have hinter : Ioc (0 : ℝ) y ∩ Iio t = Ioo 0 t := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans ht.2⟩, h2⟩⟩
    rw [heq, setIntegral_indicator measurableSet_Iio, hinter,
      MeasureTheory.integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le]
  have htri_eq : (∫ x in Ioc 0 y, g x * ∫ t in Ioc x y, f t) = ∫ t in Ioc 0 y, G t * f t :=
    hL.symm.trans (htri_swap.trans hR)
  have htri_int' : IntegrableOn (fun x ↦ g x * ∫ t in Ioc x y, f t) (Ioc 0 y) := by
    have hbound : ∃ M : ℝ, ∀ x ∈ Ioc 0 y, ‖∫ t in Ioc x y, f t‖ ≤ M :=
      ⟨∫ t in Ioc 0 y, ‖f t‖, fun x hx ↦
        (MeasureTheory.norm_integral_le_integral_norm _).trans (setIntegral_mono_set hf_y.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc_left hx.1.le)))⟩
    obtain ⟨M, hM⟩ := hbound
    refine (hg_y.norm.const_mul M).mono' ?_ ?_
    · have hmeas_inner : AEStronglyMeasurable
          (fun x ↦ ∫ t in Ioc 0 y, if x < t then g x * f t else 0)
          (volume.restrict (Ioc 0 y)) := hprod_int.integral_prod_left.aestronglyMeasurable
      refine hmeas_inner.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have heq : (fun t ↦ if x < t then g x * f t else 0) =
          (Ioi x).indicator (fun t ↦ g x * f t) := by
        ext t; by_cases h : x < t <;> simp [Set.indicator, h]
      rw [heq, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hx.1.le,
        MeasureTheory.integral_const_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
  rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_of_le hy]
  calc ∫ x in Ioc 0 y, g x * ∫ t in Ioi x, f t
      = ∫ x in Ioc 0 y, ((g x * ∫ t in Ioc x y, f t) + g x * ∫ t in Ioi y, f t) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
          rw [hsplit_x x hx, mul_add]
    _ = (∫ x in Ioc 0 y, g x * ∫ t in Ioc x y, f t) +
          ∫ x in Ioc 0 y, g x * ∫ t in Ioi y, f t :=
          MeasureTheory.integral_add htri_int' hFy_int
    _ = (∫ t in Ioc 0 y, G t * f t) + (∫ u in Ioc 0 y, g u) * ∫ t in Ioi y, f t := by
          rw [htri_eq, MeasureTheory.integral_mul_const]

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, improper form on `[0, ∞)`)**: if `f ≥ 0`
is integrable on `[0, ∞)`, `g` is locally integrable on `[0, ∞)`, `G(x) = ∫_0^x g`,
`\ol F(x) = ∫_x^∞ f`, and `|G(x)| ≤ H(x)` for a nondecreasing `H` with `∫_0^∞ H f < ∞`, then
`G f ∈ L¹([0, ∞))`, `G(y) \ol F(y) → 0`, and `∫_0^y g \ol F → +∫_0^∞ G f` as `y → ∞`
(positive sign `+`, correcting the minus sign in `July26.tex:1371`). -/
private theorem tendsto_integral_mul_survival_atTop
    {f g H : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Ici 0))
    (hg_loc : LocallyIntegrableOn g (Ici 0))
    (hH_mono : MonotoneOn H (Ici 0))
    (hGH : ∀ x ≥ 0, |∫ t in (0 : ℝ)..x, g t| ≤ H x)
    (hHf_int : IntegrableOn (fun x ↦ H x * f x) (Ici 0)) :
    IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, g t) * f x) (Ici 0) ∧
      Tendsto (fun y ↦ (∫ t in (0 : ℝ)..y, g t) * ∫ t in Ioi y, f t) atTop (𝓝 0) ∧
      Tendsto (fun y ↦ ∫ x in (0 : ℝ)..y, g x * ∫ t in Ioi x, f t) atTop
        (𝓝 (∫ x in Ici 0, (∫ t in (0 : ℝ)..x, g t) * f x)) := by
  let G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hG_cont : ContinuousOn G (Ici 0) := fun x hx ↦ by
    have hx0 : (0 : ℝ) ≤ x := hx
    have hg_ivl : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, g t) (Icc 0 (x + 1)) := by
      have hint : IntegrableOn g (uIcc 0 (x + 1)) := by
        rw [uIcc_of_le (by linarith [hx0])]
        exact hg_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
      rw [← uIcc_of_le (by linarith [hx0])]
      exact intervalIntegral.continuousOn_primitive_interval hint
    have hnhd : Icc (0 : ℝ) (x + 1) ∈ 𝓝[Ici 0] x :=
      mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one x),
        fun z hz ↦ ⟨mem_Ici.mp hz.2, (mem_Iio.mp hz.1).le⟩⟩
    exact (hg_ivl x ⟨hx0, by linarith [hx0]⟩).mono_left (nhdsWithin_le_of_mem hnhd)
  have hGf_int : IntegrableOn (fun x ↦ G x * f x) (Ici 0) := by
    refine hHf_int.mono' ((hG_cont.aestronglyMeasurable measurableSet_Ici).mul
      hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x hx)]
    exact mul_le_mul_of_nonneg_right (hGH x hx) (hf_nn x hx)
  have hbd_zero : Tendsto (fun y ↦ G y * ∫ t in Ioi y, f t) atTop (𝓝 0) := by
    have htail : Tendsto (fun y ↦ ∫ x in Ioi y, H x * f x) atTop (𝓝 0) := by
      have h0 : ∫ x in ⋂ y : ℝ, Ioi y, H x * f x = 0 := by
        have hempty : (⋂ y : ℝ, Ioi y) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ (mem_Ioi.mp ((mem_iInter.mp hx) x)).false
        rw [hempty, setIntegral_empty]
      rw [← h0]
      exact tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ioi)
        (fun _ _ h ↦ Ioi_subset_Ioi h) ⟨0, hHf_int.mono_set Ioi_subset_Ici_self⟩
    have hle : ∀ᶠ y in atTop, |G y * ∫ t in Ioi y, f t| ≤ ∫ x in Ioi y, H x * f x := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      have hf_Ioi_nn : 0 ≤ ∫ t in Ioi y, f t :=
        setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hf_nn t (hy.trans ht.le)
      have hf_Ioi_int : IntegrableOn f (Ioi y) := hf_int.mono_set (Ioi_subset_Ici hy)
      have hHf_Ioi_int : IntegrableOn (fun t ↦ H t * f t) (Ioi y) :=
        hHf_int.mono_set (Ioi_subset_Ici hy)
      rw [abs_mul, abs_of_nonneg hf_Ioi_nn]
      calc |G y| * ∫ t in Ioi y, f t ≤ H y * ∫ t in Ioi y, f t :=
            mul_le_mul_of_nonneg_right (hGH y hy) hf_Ioi_nn
        _ = ∫ t in Ioi y, H y * f t := (MeasureTheory.integral_const_mul (H y) _).symm
        _ ≤ ∫ t in Ioi y, H t * f t := by
            refine setIntegral_mono_on (hf_Ioi_int.const_mul (H y)) hHf_Ioi_int
              measurableSet_Ioi fun t ht ↦ ?_
            exact mul_le_mul_of_nonneg_right (hH_mono hy (hy.trans ht.le) ht.le)
              (hf_nn t (hy.trans ht.le))
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hle htail
  have hmain_int : Tendsto (fun y ↦ ∫ t in (0 : ℝ)..y, G t * f t) atTop
      (𝓝 (∫ x in Ici 0, G x * f x)) := by
    have heq : ∫ x in Ioi 0, G x * f x = ∫ x in Ici 0, G x * f x :=
      setIntegral_congr_set Ioi_ae_eq_Ici
    rw [← heq]
    exact intervalIntegral_tendsto_integral_Ioi 0 (hGf_int.mono_set Ioi_subset_Ici_self) tendsto_id
  refine ⟨hGf_int, hbd_zero, ?_⟩
  have heq_fub : (fun y ↦ ∫ x in (0 : ℝ)..y, g x * ∫ t in Ioi x, f t) =ᶠ[atTop]
      fun y ↦ (∫ t in (0 : ℝ)..y, G t * f t) + G y * ∫ t in Ioi y, f t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact setIntegral_Ioc_mul_survival_eq_fubini hf_int hg_loc hy
  refine Tendsto.congr' heq_fub.symm ?_
  simpa only [add_zero] using hmain_int.add hbd_zero

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, Lebesgue form on `[0, ∞)`)**: if `f ≥ 0`
is integrable on `[0, ∞)`, `g` is locally integrable on `[0, ∞)`, and
`x ↦ (∫_0^x |g|) * f x` is integrable on `[0, ∞)`, then both `g * \ol F` and `G * f` are
integrable on `[0, ∞)` and satisfy `∫_0^∞ g \ol F = +∫_0^∞ G f`. -/
private theorem setIntegral_mul_survival_eq
    {f g : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Ici 0))
    (hg_loc : LocallyIntegrableOn g (Ici 0))
    (hgf_int : IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, |g t|) * f x) (Ici 0)) :
    IntegrableOn (fun x ↦ g x * ∫ t in Ioi x, f t) (Ici 0) ∧
      IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, g t) * f x) (Ici 0) ∧
      (∫ x in Ici 0, g x * ∫ t in Ioi x, f t) =
        ∫ x in Ici 0, (∫ t in (0 : ℝ)..x, g t) * f x := by
  let H : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, |g t|
  have hH_mono : MonotoneOn H (Ici 0) := by
    intro a ha b hb hab
    dsimp [H]
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb]
    have hb_int : IntegrableOn (fun t ↦ |g t|) (Ioc 0 b) :=
      ((hg_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioc_subset_Icc_self).norm
    exact setIntegral_mono_set hb_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hab))
  have hGH : ∀ x ≥ 0, |∫ t in (0 : ℝ)..x, g t| ≤ H x := fun x hx ↦ by
    simpa only [H, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := g) hx
  obtain ⟨hGf_int, _, htend_G⟩ := tendsto_integral_mul_survival_atTop hf_nn hf_int hg_loc
    hH_mono hGH hgf_int
  have hsurv_int : IntegrableOn (fun x ↦ g x * ∫ t in Ioi x, f t) (Ici 0) := by
    have hcont_surv : ContinuousOn (fun x ↦ ∫ t in Ioi x, f t) (Ici 0) := fun x hx ↦ by
      have hx0 : (0 : ℝ) ≤ x := hx
      have hf_ivl : IntegrableOn f (uIcc 0 (x + 1)) := by
        rw [uIcc_of_le (by linarith [hx0])]
        exact hf_int.mono_set Icc_subset_Ici_self
      have hc : ContinuousOn (fun y ↦ (∫ t in Ici 0, f t) - ∫ t in (0 : ℝ)..y, f t)
          (Icc 0 (x + 1)) := by
        refine continuousOn_const.sub ?_
        rw [← uIcc_of_le (by linarith [hx0])]
        exact intervalIntegral.continuousOn_primitive_interval hf_ivl
      have hnhd : Icc (0 : ℝ) (x + 1) ∈ 𝓝[Ici 0] x :=
        mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one x),
          fun z hz ↦ ⟨mem_Ici.mp hz.2, (mem_Iio.mp hz.1).le⟩⟩
      have hFx : ContinuousWithinAt (fun y ↦ (∫ t in Ici 0, f t) - ∫ t in (0 : ℝ)..y, f t)
          (Ici 0) x := (hc x ⟨hx0, by linarith [hx0]⟩).mono_left (nhdsWithin_le_of_mem hnhd)
      have hpart_eq : ∀ y ∈ Ici (0 : ℝ),
          (∫ t in Ioi y, f t) = (∫ t in Ici 0, f t) - ∫ t in (0 : ℝ)..y, f t := fun y hy ↦ by
        have hy0 : (0 : ℝ) ≤ y := hy
        have hpart : (∫ t in Ici 0, f t) = (∫ t in (0 : ℝ)..y, f t) + ∫ t in Ioi y, f t := by
          rw [intervalIntegral.integral_of_le hy0, ← setIntegral_congr_set Ioi_ae_eq_Ici]
          have hdisj : Disjoint (Ioc 0 y) (Ioi y) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
          have hu' : Ioi (0 : ℝ) = Ioc 0 y ∪ Ioi y := by
            ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
            exact ⟨fun h ↦ (le_or_gt t y).imp (fun h1 ↦ ⟨h, h1⟩) id,
              fun h ↦ h.elim And.left fun ht ↦ hy0.trans_lt ht⟩
          rw [hu', setIntegral_union hdisj measurableSet_Ioi
            (hf_int.mono_set (fun _ h ↦ h.1.le)) (hf_int.mono_set (Ioi_subset_Ici hy0))]
        linarith
      exact hFx.congr hpart_eq (hpart_eq x hx)
    have hmeas_surv : AEStronglyMeasurable (fun x ↦ ∫ t in Ioi x, f t)
        (volume.restrict (Ici 0)) := hcont_surv.aestronglyMeasurable measurableSet_Ici
    have hg_aem : AEStronglyMeasurable g (volume.restrict (Ici 0)) := hg_loc.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun x ↦ g x * ∫ t in Ioi x, f t)
        (volume.restrict (Ici 0)) := hg_aem.mul hmeas_surv
    have hfin : HasFiniteIntegral (fun x ↦ g x * ∫ t in Ioi x, f t) (volume.restrict (Ici 0)) := by
      let μ : Measure ℝ := volume.restrict (Ici 0)
      have hμ_sf : SFinite μ := inferInstance
      let g₀ : ℝ → ℝ := hg_aem.mk g
      let f₀ : ℝ → ℝ := hf_int.aestronglyMeasurable.mk f
      have hg_meas : Measurable g₀ := hg_aem.stronglyMeasurable_mk.measurable
      have hf_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hg_ae : g =ᵐ[μ] g₀ := hg_aem.ae_eq_mk
      have hf_ae : f =ᵐ[μ] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
      let Φ : ℝ → ℝ → ℝ≥0∞ :=
        fun x t ↦ if x < t then ENNReal.ofReal |g₀ x| * ENNReal.ofReal (f₀ t) else 0
      have hΦ_meas : Measurable (Function.uncurry Φ) := by
        refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
        exact ((continuous_abs.measurable.comp hg_meas).ennreal_ofReal.comp measurable_fst).mul
          ((hf_meas.ennreal_ofReal).comp measurable_snd)
      have hswap := lintegral_lintegral_swap (μ := μ) (ν := μ) hΦ_meas.aemeasurable
      have hLHS : (∫⁻ x, ∫⁻ t, Φ x t ∂μ ∂μ) =
          ∫⁻ x, ‖g x * ∫ t in Ioi x, f t‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici, hg_ae] with x hx hxg
        have hIoi_eq : (∫⁻ t, Φ x t ∂μ) =
            ENNReal.ofReal |g₀ x| * ∫⁻ t in Ioi x, ENNReal.ofReal (f t) := by
          have hset : (fun t ↦ Φ x t) =
              (Ioi x).indicator (fun t ↦ ENNReal.ofReal |g₀ x| * ENNReal.ofReal (f₀ t)) := by
            ext t; by_cases ht : x < t <;> simp [Φ, Set.indicator, ht]
          have hinter : Ioi x ∩ Ici 0 = Ioi x := by
            ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ici]
            exact ⟨And.left, fun h ↦ ⟨h, (hx : (0 : ℝ) ≤ x).trans h.le⟩⟩
          rw [hset, setLIntegral_indicator measurableSet_Ioi, hinter,
            lintegral_const_mul _ hf_meas.ennreal_ofReal]
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ici hx) hf_ae] with t ht
          rw [← ht]
        have hf_Ioi_nn : ∀ t ∈ Ioi x, 0 ≤ f t := fun t ht ↦ hf_nn t (hx.trans ht.le)
        have h_ofReal_int : (∫⁻ t in Ioi x, ENNReal.ofReal (f t)) =
            ENNReal.ofReal (∫ t in Ioi x, f t) :=
          (ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set (Ioi_subset_Ici hx))
            (ae_restrict_of_forall_mem measurableSet_Ioi hf_Ioi_nn)).symm
        have hf_int_nn : 0 ≤ ∫ t in Ioi x, f t :=
          setIntegral_nonneg measurableSet_Ioi hf_Ioi_nn
        calc ∫⁻ t, Φ x t ∂μ
            = ENNReal.ofReal |g x * ∫ t in Ioi x, f t| := by
                rw [hIoi_eq, h_ofReal_int, ← ENNReal.ofReal_mul (abs_nonneg _), ← hxg,
                  abs_mul, abs_of_nonneg hf_int_nn]
          _ = ‖g x * ∫ t in Ioi x, f t‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      have hRHS : (∫⁻ t, ∫⁻ x, Φ x t ∂μ ∂μ) =
          ∫⁻ t, ‖(∫ u in (0 : ℝ)..t, |g u|) * f t‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici, hf_ae] with t ht htf
        have hIic_eq : (∫⁻ x, Φ x t ∂μ) =
            (∫⁻ x in Ioc 0 t, ENNReal.ofReal |g x|) * ENNReal.ofReal (f₀ t) := by
          have hset : (fun x ↦ Φ x t) =
              (Iio t).indicator (fun x ↦ ENNReal.ofReal |g₀ x| * ENNReal.ofReal (f₀ t)) := by
            ext x; by_cases hx : x < t <;> simp [Φ, Set.indicator, hx]
          have hg_abs_meas : Measurable fun x ↦ ENNReal.ofReal |g₀ x| :=
            (continuous_abs.measurable.comp hg_meas).ennreal_ofReal
          rw [hset, setLIntegral_indicator measurableSet_Iio, Iio_inter_Ici,
            lintegral_mul_const _ hg_abs_meas]
          congr 1
          rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc : (Ico 0 t : Set ℝ) =ᵐ[volume] Ioc 0 t)]
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ h ↦ h.1.le) hg_ae] with x hx
          rw [← hx]
        have hg_Ioc_int : IntegrableOn (fun x ↦ |g x|) (Ioc 0 t) :=
          ((hg_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
            Ioc_subset_Icc_self).norm
        have h_ofReal_g : (∫⁻ x in Ioc 0 t, ENNReal.ofReal |g x|) =
            ENNReal.ofReal (∫ x in (0 : ℝ)..t, |g x|) := by
          rw [intervalIntegral.integral_of_le ht]
          exact (ofReal_integral_eq_lintegral_ofReal hg_Ioc_int
            (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
        have hH_nn : 0 ≤ ∫ u in (0 : ℝ)..t, |g u| :=
          intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _
        calc ∫⁻ x, Φ x t ∂μ
            = ENNReal.ofReal |(∫ u in (0 : ℝ)..t, |g u|) * f t| := by
                rw [hIic_eq, h_ofReal_g, ← htf, ← ENNReal.ofReal_mul hH_nn,
                  abs_of_nonneg (mul_nonneg hH_nn (hf_nn t ht))]
          _ = ‖(∫ u in (0 : ℝ)..t, |g u|) * f t‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      rw [HasFiniteIntegral, ← hLHS, hswap, hRHS]
      exact hgf_int.hasFiniteIntegral
    exact ⟨hmeas, hfin⟩
  refine ⟨hsurv_int, hGf_int, ?_⟩
  have htend_surv : Tendsto (fun y ↦ ∫ x in (0 : ℝ)..y, g x * ∫ t in Ioi x, f t) atTop
      (𝓝 (∫ x in Ici 0, g x * ∫ t in Ioi x, f t)) := by
    have heq : ∫ x in Ioi 0, g x * ∫ t in Ioi x, f t =
        ∫ x in Ici 0, g x * ∫ t in Ioi x, f t :=
      setIntegral_congr_set Ioi_ae_eq_Ici
    rw [← heq]
    exact intervalIntegral_tendsto_integral_Ioi 0 (hsurv_int.mono_set Ioi_subset_Ici_self)
      tendsto_id
  exact tendsto_nhds_unique htend_surv htend_G

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, nonnegative Lebesgue form on `[0, ∞)`)**:
if `f ≥ 0` and `g ≥ 0` with `f ∈ L¹([0, ∞))`, `g ∈ L¹_loc([0, ∞))`, and `G f ∈ L¹([0, ∞))`, then
`g \ol F ∈ L¹([0, ∞))` and `∫_0^∞ g \ol F = +∫_0^∞ G f`. -/
private theorem setIntegral_mul_survival_eq_of_nonneg
    {f g : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Ici 0))
    (hg_nn : ∀ x ≥ 0, 0 ≤ g x) (hg_loc : LocallyIntegrableOn g (Ici 0))
    (hGf_int : IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, g t) * f x) (Ici 0)) :
    IntegrableOn (fun x ↦ g x * ∫ t in Ioi x, f t) (Ici 0) ∧
      (∫ x in Ici 0, g x * ∫ t in Ioi x, f t) =
        ∫ x in Ici 0, (∫ t in (0 : ℝ)..x, g t) * f x := by
  have hcon : IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, |g t|) * f x) (Ici 0) :=
    hGf_int.congr_fun (fun x hx ↦ by
      have heq : (∫ t in (0 : ℝ)..x, |g t|) = ∫ t in (0 : ℝ)..x, g t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le hx] at ht
        exact abs_of_nonneg (hg_nn t ht.1.le)
      rw [heq]) measurableSet_Ici
  obtain ⟨h1, _, h3⟩ := setIntegral_mul_survival_eq hf_nn hf_int hg_loc hcon
  exact ⟨h1, h3⟩

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, improper form on `(-∞, 0]`)**: if `f ≥ 0`
is integrable on `(-∞, 0]`, `g` is locally integrable on `(-∞, 0]`, `G⁻(x) = ∫_x^0 g`,
`F(x) = ∫_{-∞}^x f`, and `|G⁻(x)| ≤ H(x)` for a nonincreasing `H` on `(-∞, 0]` with
`∫_{-∞}^0 H f < ∞`, then `G⁻ f ∈ L¹((-∞, 0])`, `G⁻(y) F(y) → 0`, and
`∫_y^0 g F → +∫_{-∞}^0 G⁻ f` as `y → -∞`. -/
private theorem tendsto_integral_mul_cdf_atBot
    {f g H : ℝ → ℝ} (hf_nn : ∀ x ≤ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Iic 0))
    (hg_loc : LocallyIntegrableOn g (Iic 0))
    (hH_anti : AntitoneOn H (Iic 0))
    (hGH : ∀ x ≤ 0, |∫ t in x..0, g t| ≤ H x)
    (hHf_int : IntegrableOn (fun x ↦ H x * f x) (Iic 0)) :
    IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0) ∧
      Tendsto (fun y ↦ (∫ t in y..0, g t) * ∫ t in Iic y, f t) atBot (𝓝 0) ∧
      Tendsto (fun y ↦ ∫ x in y..0, g x * ∫ t in Iic x, f t) atBot
        (𝓝 (∫ x in Iic 0, (∫ t in x..0, g t) * f x)) := by
  let fR : ℝ → ℝ := fun x ↦ f (-x)
  let gR : ℝ → ℝ := fun x ↦ g (-x)
  let HR : ℝ → ℝ := fun x ↦ H (-x)
  let mNeg : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hmap : Measure.map (fun x : ℝ ↦ -x) volume = volume := Measure.map_neg_eq_self volume
  have hfR_nn : ∀ x ≥ 0, 0 ≤ fR x := fun x hx ↦ hf_nn (-x) (neg_nonpos.mpr hx)
  have hfR_int : IntegrableOn fR (Ici 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := fR) (s := Ici 0)
    rw [hmap] at him
    have hcomp : (fR ∘ fun x : ℝ ↦ -x) = f := by ext x; simp [fR]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
    refine him.mpr ?_
    rw [hcomp, hpre]
    exact hf_int
  have hgR_loc : LocallyIntegrableOn gR (Ici 0) := by
    intro x _
    have h1 : IntegrableOn g (Icc (-x - 1) 0) :=
      hg_loc.integrableOn_compact_subset Icc_subset_Iic_self isCompact_Icc
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := gR) (s := Icc 0 (x + 1))
    rw [hmap] at him
    have hcomp : (gR ∘ fun y : ℝ ↦ -y) = g := by ext y; simp [gR]
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Icc 0 (x + 1) ⊆ Icc (-x - 1) 0 := fun t ht ↦ by
      rw [Set.mem_preimage, mem_Icc] at ht
      exact ⟨by linarith, by linarith⟩
    have h2 : IntegrableOn gR (Icc 0 (x + 1)) := him.mpr (by rw [hcomp]; exact h1.mono_set hpre)
    exact ⟨Icc 0 (x + 1), mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio,
      mem_Iio.mpr (lt_add_one x), fun z hz ↦ ⟨mem_Ici.mp hz.2, (mem_Iio.mp hz.1).le⟩⟩, h2⟩
  have hHR_mono : MonotoneOn HR (Ici 0) := fun a ha b hb hab ↦
    hH_anti (mem_Iic.mpr (neg_nonpos.mpr hb)) (mem_Iic.mpr (neg_nonpos.mpr ha)) (neg_le_neg hab)
  have hGHR : ∀ x ≥ 0, |∫ t in (0 : ℝ)..x, gR t| ≤ HR x := fun x hx ↦ by
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
    simp only [neg_zero] at hcomp
    rw [hcomp]
    exact hGH (-x) (neg_nonpos.mpr hx)
  have hHRf_int : IntegrableOn (fun x ↦ HR x * fR x) (Ici 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := fun x ↦ HR x * fR x) (s := Ici 0)
    rw [hmap] at him
    have hcomp : ((fun x ↦ HR x * fR x) ∘ fun x : ℝ ↦ -x) = fun x ↦ H x * f x := by
      ext x; simp [HR, fR]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
    refine him.mpr ?_
    rw [hcomp, hpre]
    exact hHf_int
  obtain ⟨hGfR_int, hbdR, htendR⟩ := tendsto_integral_mul_survival_atTop hfR_nn hfR_int hgR_loc
    hHR_mono hGHR hHRf_int
  have hGf_int : IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ (∫ t in x..0, g t) * f x) (s := Iic 0)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
    rw [hmap, hpre] at him
    refine him.mpr (hGfR_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ici)
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
    simp only [Function.comp_apply, neg_zero] at hcomp ⊢
    rw [hcomp]
  have hbd : Tendsto (fun y ↦ (∫ t in y..0, g t) * ∫ t in Iic y, f t) atBot (𝓝 0) := by
    have hcomp_t : (fun y ↦ (∫ t in y..0, g t) * ∫ t in Iic y, f t) =
        fun y ↦ (∫ t in (0 : ℝ)..(-y), gR t) * ∫ t in Ioi (-y), fR t := by
      ext y
      have h1 := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := -y)
      simp only [neg_zero, neg_neg] at h1
      have h2 : (∫ t in Iic y, f t) = ∫ t in Ioi (-y), fR t := by simp [fR]
      rw [h1, h2]
    rw [hcomp_t]
    exact hbdR.comp tendsto_neg_atBot_atTop
  have htend : Tendsto (fun y ↦ ∫ x in y..0, g x * ∫ t in Iic x, f t) atBot
      (𝓝 (∫ x in Iic 0, (∫ t in x..0, g t) * f x)) := by
    have hL : (fun y ↦ ∫ x in y..0, g x * ∫ t in Iic x, f t) =
        fun y ↦ ∫ x in (0 : ℝ)..(-y), gR x * ∫ t in Ioi x, fR t := by
      ext y
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun x ↦ g x * ∫ t in Iic x, f t) (a := 0) (b := -y)
      simp only [neg_zero, neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have h2 : (∫ t in Iic (-x), f t) = ∫ t in Ioi x, fR t := by simp [fR]
      simp only [gR, h2]
    have hR : (∫ x in Iic 0, (∫ t in x..0, g t) * f x) =
        ∫ x in Ici 0, (∫ t in (0 : ℝ)..x, gR t) * fR x := by
      rw [integral_Ici_eq_integral_Ioi]
      have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x ↦ (∫ t in (-x)..0, g t) * f (-x))
      simp only [neg_zero] at hcomp
      have heq1 : (∫ x in Iic 0, (∫ t in x..0, g t) * f x) =
          ∫ x in Iic 0, (∫ t in (-(-x))..0, g t) * f (-(-x)) :=
        setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp only [neg_neg]
      rw [heq1, hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      have h1 := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
      simp only [neg_zero] at h1
      rw [h1]
    rw [hL, hR]
    exact htendR.comp tendsto_neg_atBot_atTop
  exact ⟨hGf_int, hbd, htend⟩

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, Lebesgue form on `(-∞, 0]`)**: if `f ≥ 0`
is integrable on `(-∞, 0]`, `g` is locally integrable on `(-∞, 0]`, and
`x ↦ (∫_x^0 |g|) * f x` is integrable on `(-∞, 0]`, then both `g * F` and `(∫_·^0 g) * f` are
integrable on `(-∞, 0]` and satisfy `∫_{-∞}^0 g F = ∫_{-∞}^0 (∫_x^0 g) f(x) dx`. -/
private theorem setIntegral_mul_cdf_eq
    {f g : ℝ → ℝ} (hf_nn : ∀ x ≤ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Iic 0))
    (hg_loc : LocallyIntegrableOn g (Iic 0))
    (hgf_int : IntegrableOn (fun x ↦ (∫ t in x..0, |g t|) * f x) (Iic 0)) :
    IntegrableOn (fun x ↦ g x * ∫ t in Iic x, f t) (Iic 0) ∧
      IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0) ∧
      (∫ x in Iic 0, g x * ∫ t in Iic x, f t) =
        ∫ x in Iic 0, (∫ t in x..0, g t) * f x := by
  let fR : ℝ → ℝ := fun x ↦ f (-x)
  let gR : ℝ → ℝ := fun x ↦ g (-x)
  let mNeg : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hmap : Measure.map (fun x : ℝ ↦ -x) volume = volume := Measure.map_neg_eq_self volume
  have hfR_nn : ∀ x ≥ 0, 0 ≤ fR x := fun x hx ↦ hf_nn (-x) (neg_nonpos.mpr hx)
  have hfR_int : IntegrableOn fR (Ici 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := fR) (s := Ici 0)
    rw [hmap] at him
    have hcomp : (fR ∘ fun x : ℝ ↦ -x) = f := by ext x; simp [fR]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
    refine him.mpr ?_
    rw [hcomp, hpre]
    exact hf_int
  have hgR_loc : LocallyIntegrableOn gR (Ici 0) := by
    intro x _
    have h1 : IntegrableOn g (Icc (-x - 1) 0) :=
      hg_loc.integrableOn_compact_subset Icc_subset_Iic_self isCompact_Icc
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := gR) (s := Icc 0 (x + 1))
    rw [hmap] at him
    have hcomp : (gR ∘ fun y : ℝ ↦ -y) = g := by ext y; simp [gR]
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Icc 0 (x + 1) ⊆ Icc (-x - 1) 0 := fun t ht ↦ by
      rw [Set.mem_preimage, mem_Icc] at ht
      exact ⟨by linarith, by linarith⟩
    have h2 : IntegrableOn gR (Icc 0 (x + 1)) := him.mpr (by rw [hcomp]; exact h1.mono_set hpre)
    exact ⟨Icc 0 (x + 1), mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio,
      mem_Iio.mpr (lt_add_one x), fun z hz ↦ ⟨mem_Ici.mp hz.2, (mem_Iio.mp hz.1).le⟩⟩, h2⟩
  have hgfR_int : IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, |gR t|) * fR x) (Ici 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ (∫ t in (0 : ℝ)..x, |gR t|) * fR x) (s := Ici 0)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
    rw [hmap, hpre] at him
    refine him.mpr (hgf_int.congr_fun (fun x _ ↦ ?_) measurableSet_Iic)
    have hcomp := intervalIntegral.integral_comp_neg (f := fun t ↦ |g t|) (a := 0) (b := -x)
    simp only [Function.comp_apply, gR, fR, neg_zero, neg_neg] at hcomp ⊢
    rw [hcomp]
  obtain ⟨hsurvR_int, hGfR_int, heqR⟩ :=
    setIntegral_mul_survival_eq hfR_nn hfR_int hgR_loc hgfR_int
  have hcdf_int : IntegrableOn (fun x ↦ g x * ∫ t in Iic x, f t) (Iic 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ g x * ∫ t in Iic x, f t) (s := Iic 0)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
    rw [hmap, hpre] at him
    refine him.mpr (hsurvR_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ici)
    have h2 : (∫ t in Iic (-x), f t) = ∫ t in Ioi x, fR t := by simp [fR]
    simp only [Function.comp_apply, gR, h2]
  have hGf_int : IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ (∫ t in x..0, g t) * f x) (s := Iic 0)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
    rw [hmap, hpre] at him
    refine him.mpr (hGfR_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ici)
    have h1 := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
    simp only [Function.comp_apply, neg_zero] at h1 ⊢
    rw [h1]
  refine ⟨hcdf_int, hGf_int, ?_⟩
  have hL : (∫ x in Iic 0, g x * ∫ t in Iic x, f t) =
      ∫ x in Ici 0, gR x * ∫ t in Ioi x, fR t := by
    rw [integral_Ici_eq_integral_Ioi]
    have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x ↦ g (-x) * ∫ t in Iic (-x), f t)
    simp only [neg_zero] at hcomp
    have heq1 : (∫ x in Iic 0, g x * ∫ t in Iic x, f t) =
        ∫ x in Iic 0, g (-(-x)) * ∫ t in Iic (-(-x)), f t :=
      setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp only [neg_neg]
    rw [heq1, hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have h2 : (∫ t in Iic (-x), f t) = ∫ t in Ioi x, fR t := by simp [fR]
    simp only [gR, h2]
  have hR : (∫ x in Iic 0, (∫ t in x..0, g t) * f x) =
      ∫ x in Ici 0, (∫ t in (0 : ℝ)..x, gR t) * fR x := by
    rw [integral_Ici_eq_integral_Ioi]
    have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x ↦ (∫ t in (-x)..0, g t) * f (-x))
    simp only [neg_zero] at hcomp
    have heq1 : (∫ x in Iic 0, (∫ t in x..0, g t) * f x) =
        ∫ x in Iic 0, (∫ t in (-(-x))..0, g t) * f (-(-x)) :=
      setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp only [neg_neg]
    rw [heq1, hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have h1 := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
    simp only [neg_zero] at h1
    rw [h1]
  rw [hL, hR, heqR]

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, nonnegative Lebesgue form on `(-∞, 0]`)**:
if `f ≥ 0` and `g ≥ 0` on `(-∞, 0]` with `f ∈ L¹((-∞, 0])`, `g ∈ L¹_loc((-∞, 0])`, and
`(∫_·^0 g) * f ∈ L¹((-∞, 0])`, then `g F ∈ L¹((-∞, 0])` and
`∫_{-∞}^0 g F = ∫_{-∞}^0 (∫_x^0 g) f(x) dx`. -/
private theorem setIntegral_mul_cdf_eq_of_nonneg
    {f g : ℝ → ℝ} (hf_nn : ∀ x ≤ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Iic 0))
    (hg_nn : ∀ x ≤ 0, 0 ≤ g x) (hg_loc : LocallyIntegrableOn g (Iic 0))
    (hGf_int : IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0)) :
    IntegrableOn (fun x ↦ g x * ∫ t in Iic x, f t) (Iic 0) ∧
      (∫ x in Iic 0, g x * ∫ t in Iic x, f t) =
        ∫ x in Iic 0, (∫ t in x..0, g t) * f x := by
  have hcon : IntegrableOn (fun x ↦ (∫ t in x..0, |g t|) * f x) (Iic 0) :=
    hGf_int.congr_fun (fun x hx ↦ by
      have heq : (∫ t in x..0, |g t|) = ∫ t in x..0, g t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le hx] at ht
        exact abs_of_nonneg (hg_nn t ht.2)
      rw [heq]) measurableSet_Iic
  obtain ⟨h1, _, h3⟩ := setIntegral_mul_cdf_eq hf_nn hf_int hg_loc hcon
  exact ⟨h1, h3⟩

end IntegrationByParts

section LayerCakeFubini

/-- Layer-cake Fubini change of variables on the positive trade region `{y | 0 < nOfY y}`:
rewrites `∫_{nOfY y > 0} ((∫_0^{nOfY y} w) - g y * nOfY y) * f y dy` as
`∫_{x ∈ S} (w x * ∫_{yOfN x}^∞ f(y) dy - ∫_{yOfN x}^∞ g(y) f(y) dy) dx`, without
differentiating `yOfN`. -/
private theorem setIntegral_fubini_pos_eq
    {f g w nOfY yOfN : ℝ → ℝ} {S : Set ℝ}
    (hF_int : Integrable
      (fun p : ℝ × ℝ ↦ if 0 < p.2 ∧ p.2 < nOfY p.1 then (w p.2 - g p.1) * f p.1 else 0)
      (volume.prod volume))
    (hn_meas : Measurable nOfY) (hS_meas : MeasurableSet S) (hS_pos : ∀ x ∈ S, 0 < x)
    (h_equiv : ∀ y x : ℝ, 0 < x → (x < nOfY y ↔ x ∈ S ∧ yOfN x < y))
    (hw_int : ∀ y : ℝ, 0 < nOfY y → IntegrableOn w (Ioc 0 (nOfY y)))
    (hf_int : Integrable f volume) (hgf_int : Integrable (fun y ↦ g y * f y) volume) :
    (∫ y in {y : ℝ | 0 < nOfY y}, ((∫ x in (0 : ℝ)..(nOfY y), w x) - g y * nOfY y) * f y) =
      ∫ x in S, ((w x * ∫ y in Ioi (yOfN x), f y) - ∫ y in Ioi (yOfN x), g y * f y) := by
  let F : ℝ × ℝ → ℝ :=
    fun p ↦ if 0 < p.2 ∧ p.2 < nOfY p.1 then (w p.2 - g p.1) * f p.1 else 0
  have hswap : (∫ y, ∫ x, F (y, x)) = ∫ x, ∫ y, F (y, x) :=
    integral_integral_swap (f := fun y x ↦ F (y, x)) hF_int
  have hmeas_y : MeasurableSet {y : ℝ | 0 < nOfY y} := measurableSet_lt measurable_const hn_meas
  have hLHS : (∫ y, ∫ x, F (y, x)) =
      ∫ y in {y : ℝ | 0 < nOfY y}, ((∫ x in (0 : ℝ)..(nOfY y), w x) - g y * nOfY y) * f y := by
    rw [← MeasureTheory.integral_indicator hmeas_y]
    congr 1
    ext y
    by_cases hy : 0 < nOfY y
    · rw [Set.indicator_of_mem (show y ∈ {y | 0 < nOfY y} from hy)]
      have hset : (fun x ↦ F (y, x)) = (Ioo 0 (nOfY y)).indicator (fun x ↦ (w x - g y) * f y) := by
        ext x; by_cases hx : 0 < x ∧ x < nOfY y <;> simp [F, Set.indicator, hx]
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_mul_const,
        integral_sub (hw_int y hy) (integrableOn_const (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)), setIntegral_const,
        Real.volume_real_Ioc_of_le hy.le, sub_zero, smul_eq_mul, mul_comm (nOfY y) (g y),
        ← intervalIntegral.integral_of_le hy.le]
    · rw [Set.indicator_of_notMem (show y ∉ {y | 0 < nOfY y} from hy)]
      have h0 : (fun x ↦ F (y, x)) = 0 := by
        ext x
        have hnot : ¬ (0 < x ∧ x < nOfY y) := fun h ↦ hy (h.1.trans h.2)
        simp [F, hnot]
      simp [h0]
  have hRHS : (∫ x, ∫ y, F (y, x)) =
      ∫ x in S, ((w x * ∫ y in Ioi (yOfN x), f y) - ∫ y in Ioi (yOfN x), g y * f y) := by
    rw [← MeasureTheory.integral_indicator hS_meas]
    congr 1
    ext x
    by_cases hxS : x ∈ S
    · have hx0 : 0 < x := hS_pos x hxS
      rw [Set.indicator_of_mem hxS]
      have hset : (fun y ↦ F (y, x)) =
          (Ioi (yOfN x)).indicator (fun y ↦ w x * f y - g y * f y) := by
        ext y
        by_cases hy : yOfN x < y
        · have hcond : 0 < x ∧ x < nOfY y := ⟨hx0, (h_equiv y x hx0).mpr ⟨hxS, hy⟩⟩
          simp only [F, hcond, and_self, ↓reduceIte, Set.indicator_of_mem (mem_Ioi.mpr hy),
            sub_mul]
        · have hcond : ¬ (0 < x ∧ x < nOfY y) := fun h ↦ hy ((h_equiv y x hx0).mp h.2).2
          simp only [F, hcond, ↓reduceIte, Set.indicator_of_notMem (mem_Ioi.not.mpr hy)]
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioi,
        integral_sub (hf_int.integrableOn.const_mul (w x)) hgf_int.integrableOn,
        MeasureTheory.integral_const_mul]
    · rw [Set.indicator_of_notMem hxS]
      have h0 : (fun y ↦ F (y, x)) = 0 := by
        ext y
        have hnot : ¬ (0 < x ∧ x < nOfY y) := fun h ↦ hxS ((h_equiv y x h.1).mp h.2).1
        simp [F, hnot]
      simp [h0]
  exact hLHS.symm.trans (hswap.trans hRHS)

/-- Layer-cake Fubini change of variables on the negative trade region `{y | nOfY y < 0}`:
rewrites `∫_{nOfY y < 0} (-(∫_{nOfY y}^0 w) - g y * nOfY y) * f y dy` as
`∫_{x ∈ S} (-(w x * ∫_{-∞}^{yOfN x} f(y) dy) + ∫_{-∞}^{yOfN x} g(y) f(y) dy) dx`, without
differentiating `yOfN`. -/
private theorem setIntegral_fubini_neg_eq
    {f g w nOfY yOfN : ℝ → ℝ} {S : Set ℝ}
    (hF_int : Integrable
      (fun p : ℝ × ℝ ↦ if nOfY p.1 < p.2 ∧ p.2 < 0 then (g p.1 - w p.2) * f p.1 else 0)
      (volume.prod volume))
    (hn_meas : Measurable nOfY) (hS_meas : MeasurableSet S) (hS_neg : ∀ x ∈ S, x < 0)
    (h_equiv : ∀ y x : ℝ, x < 0 → (nOfY y < x ↔ x ∈ S ∧ y < yOfN x))
    (hw_int : ∀ y : ℝ, nOfY y < 0 → IntegrableOn w (Ioc (nOfY y) 0))
    (hf_int : Integrable f volume) (hgf_int : Integrable (fun y ↦ g y * f y) volume) :
    (∫ y in {y : ℝ | nOfY y < 0},
        (-(∫ x in (nOfY y)..0, w x) - g y * nOfY y) * f y) =
      ∫ x in S, (-(w x * ∫ y in Iic (yOfN x), f y) + ∫ y in Iic (yOfN x), g y * f y) := by
  let F : ℝ × ℝ → ℝ :=
    fun p ↦ if nOfY p.1 < p.2 ∧ p.2 < 0 then (g p.1 - w p.2) * f p.1 else 0
  have hswap : (∫ y, ∫ x, F (y, x)) = ∫ x, ∫ y, F (y, x) :=
    integral_integral_swap (f := fun y x ↦ F (y, x)) hF_int
  have hmeas_y : MeasurableSet {y : ℝ | nOfY y < 0} := measurableSet_lt hn_meas measurable_const
  have hLHS : (∫ y, ∫ x, F (y, x)) =
      ∫ y in {y : ℝ | nOfY y < 0}, (-(∫ x in (nOfY y)..0, w x) - g y * nOfY y) * f y := by
    rw [← MeasureTheory.integral_indicator hmeas_y]
    congr 1
    ext y
    by_cases hy : nOfY y < 0
    · rw [Set.indicator_of_mem (show y ∈ {y | nOfY y < 0} from hy)]
      have hset : (fun x ↦ F (y, x)) = (Ioo (nOfY y) 0).indicator (fun x ↦ (g y - w x) * f y) := by
        ext x; by_cases hx : nOfY y < x ∧ x < 0 <;> simp [F, Set.indicator, hx]
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_mul_const,
        integral_sub (integrableOn_const (C := g y) (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) (hw_int y hy), setIntegral_const,
        Real.volume_real_Ioc_of_le hy.le, zero_sub, smul_eq_mul,
        ← intervalIntegral.integral_of_le hy.le]
      congr 1
      ring
    · rw [Set.indicator_of_notMem (show y ∉ {y | nOfY y < 0} from hy)]
      have h0 : (fun x ↦ F (y, x)) = 0 := by
        ext x
        have hnot : ¬ (nOfY y < x ∧ x < 0) := fun h ↦ hy (h.1.trans h.2)
        simp [F, hnot]
      simp [h0]
  have hRHS : (∫ x, ∫ y, F (y, x)) =
      ∫ x in S, (-(w x * ∫ y in Iic (yOfN x), f y) + ∫ y in Iic (yOfN x), g y * f y) := by
    rw [← MeasureTheory.integral_indicator hS_meas]
    congr 1
    ext x
    by_cases hxS : x ∈ S
    · have hx0 : x < 0 := hS_neg x hxS
      rw [Set.indicator_of_mem hxS]
      have hset : (fun y ↦ F (y, x)) =
          (Iio (yOfN x)).indicator (fun y ↦ g y * f y - w x * f y) := by
        ext y
        by_cases hy : y < yOfN x
        · have hcond : nOfY y < x ∧ x < 0 := ⟨(h_equiv y x hx0).mpr ⟨hxS, hy⟩, hx0⟩
          simp only [F, hcond, and_self, ↓reduceIte, Set.indicator_of_mem (mem_Iio.mpr hy),
            sub_mul]
        · have hcond : ¬ (nOfY y < x ∧ x < 0) := fun h ↦ hy ((h_equiv y x hx0).mp h.1).2
          simp only [F, hcond, ↓reduceIte, Set.indicator_of_notMem (mem_Iio.not.mpr hy)]
      rw [hset, MeasureTheory.integral_indicator measurableSet_Iio,
        setIntegral_congr_set Iio_ae_eq_Iic,
        integral_sub hgf_int.integrableOn (hf_int.integrableOn.const_mul (w x)),
        MeasureTheory.integral_const_mul]
      ring
    · rw [Set.indicator_of_notMem hxS]
      have h0 : (fun y ↦ F (y, x)) = 0 := by
        ext y
        have hnot : ¬ (nOfY y < x ∧ x < 0) := fun h ↦ hxS ((h_equiv y x h.2).mp h.1).1
        simp [F, hnot]
      simp [h0]
  exact hLHS.symm.trans (hswap.trans hRHS)

end LayerCakeFubini

open scoped Topology

section Helpers
private lemma hasDerivAt_quad (c x : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * x) x :=
  ((hasDerivAt_pow 2 x).const_mul c).congr_deriv (by ring)
private lemma hasDerivAt_symQ {γc : ℝ} {P : ℝ → ℝ} (hPs : IsPriceSchedule P) {n : ℝ}
    (hn : n ≠ 0) : HasDerivAt (fun t ↦ (γc / 2) * t ^ 2 + P t) (γc * n + deriv P n) n :=
  ((hasDerivAt_quad (γc / 2) n).fun_add (hPs.differentiableAt hn).hasDerivAt).congr_deriv (by ring)
private lemma quad_upper_bound {γc : ℝ} (hγc : 0 < γc) (n y : ℝ) :
    n * y - (γc / 2) * n ^ 2 ≤ y ^ 2 / (2 * γc) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (γc * n - y)]
private lemma strictConvexOn_const_mul_sq {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ Set.univ (fun n : ℝ ↦ c * n ^ 2) :=
  ⟨convex_univ, fun _ _ _ _ hxy _ _ ha hb hab ↦ by
    have h := (Even.strictConvexOn_pow (n := 2) even_two (by decide)).2 (mem_univ _)
      (mem_univ _) hxy ha hb hab; simp only [smul_eq_mul] at h ⊢; nlinarith⟩
private lemma continuous_sum_apply {K : ℕ} (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun v : Fin K → ℝ ↦ ∑ k, f (v k)) := by
  suffices ∀ s : Finset (Fin K), Continuous (fun v : Fin K → ℝ ↦ ∑ k ∈ s, f (v k)) from
    this Finset.univ
  intro s; refine Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]; exact (hf.comp (continuous_apply a)).add ih
private lemma convexOn_tangent_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (x₀ : ℝ)
    (hdiff : DifferentiableAt ℝ f x₀) (n : ℝ) : f x₀ + deriv f x₀ * (n - x₀) ≤ f n := by
  rcases lt_trichotomy n x₀ with h | rfl | h
  · linarith [(div_le_iff₀ (sub_pos.mpr h)).mp
      (by simpa [slope_def_field] using hf.slope_le_deriv (mem_univ n) (mem_univ x₀) h hdiff)]
  · simp
  · linarith [(le_div_iff₀ (sub_pos.mpr h)).mp
      (by simpa [slope_def_field] using hf.deriv_le_slope (mem_univ x₀) (mem_univ n) h hdiff)]
private lemma nonpos_second_deriv_of_isMaxOn {φ φ' : ℝ → ℝ} {δ d₂ : ℝ} (hδ : 0 < δ)
    (hmax : IsMaxOn φ univ 0) (hφ : ∀ t ∈ Ioo (-δ) δ, HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' d₂ 0) : d₂ ≤ 0 := by
  by_contra! hd₂
  have h0 := (hmax.isLocalMax univ_mem).hasDerivAt_eq_zero (hφ 0 ⟨by linarith, hδ⟩)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hasDerivAt_iff_tendsto_slope.mp hφ').mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ ht ↦ ht.ne')).eventually (Ioi_mem_nhds hd₂))
  let t₀ := min (δ / 2) (r / 2); have ht₀ : 0 < t₀ := lt_min (half_pos hδ) (half_pos hr)
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ φ' ht₀
    (fun t ht ↦ (hφ t ⟨by linarith [ht.1], by linarith [ht.2, min_le_left (δ / 2) (r / 2)]⟩
      ).continuousAt.continuousWithinAt)
    fun t ht ↦ hφ t ⟨by linarith [ht.1], by linarith [ht.2, min_le_left (δ / 2) (r / 2)]⟩
  have hcb : c ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    linarith [hc.2, min_le_right (δ / 2) (r / 2)]
  have hcs : 0 < slope φ' 0 c := hsub ⟨hcb, hc.1⟩
  rw [slope_def_field, h0, sub_zero, sub_zero, div_pos_iff_of_pos_right hc.1, hce, sub_zero,
    div_pos_iff_of_pos_right ht₀] at hcs; exact hcs.not_ge (sub_nonpos.mpr (hmax (mem_univ t₀)))
private lemma strictConvexOn_univ_of_halfLines {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_diff : ∀ n ≠ 0, DifferentiableAt ℝ g n) (hmono_neg : StrictMonoOn (deriv g) (Iio 0))
    (hmono_pos : StrictMonoOn (deriv g) (Ioi 0))
    (hcross : ∀ t < 0, ∀ s > 0, deriv g t ≤ deriv g s) : StrictConvexOn ℝ Set.univ g := by
  have hg_neg : StrictConvexOn ℝ (Iic 0) g := (by rwa [interior_Iic] : StrictMonoOn (deriv g)
    (interior (Iic 0))).strictConvexOn_of_deriv (convex_Iic 0) hg_cont.continuousOn
  have hg_pos : StrictConvexOn ℝ (Ici 0) g := (by rwa [interior_Ici] : StrictMonoOn (deriv g)
    (interior (Ici 0))).strictConvexOn_of_deriv (convex_Ici 0) hg_cont.continuousOn
  have hslope {t s : ℝ} (ht : t < 0) (hs : 0 < s) :
      (g 0 - g t) / (0 - t) < (g s - g 0) / (s - 0) := by
    obtain ⟨c₁, hc₁, h₁⟩ := exists_deriv_eq_slope g ht hg_cont.continuousOn fun x hx ↦
      (hg_diff x hx.2.ne).differentiableWithinAt
    obtain ⟨c₂, hc₂, h₂⟩ := exists_deriv_eq_slope g hs hg_cont.continuousOn fun x hx ↦
      (hg_diff x hx.1.ne').differentiableWithinAt
    exact h₁ ▸ h₂ ▸ (hmono_neg hc₁.2 (mem_Iio.mpr (by linarith [hc₁.2]))
      (by linarith [hc₁.2])).trans_le (hcross (c₁ / 2) (by linarith [hc₁.2]) c₂ hc₂.1)
  refine strictConvexOn_of_slope_strict_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
  by_cases hz0 : z ≤ 0
  · exact hg_neg.slope_strict_mono_adjacent (mem_Iic.mpr (by linarith)) hz0 hxy hyz
  by_cases hx0 : 0 ≤ x
  · exact hg_pos.slope_strict_mono_adjacent hx0 (mem_Ici.mpr (by linarith)) hxy hyz
  push Not at hz0 hx0; rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h2 := hslope hy hz0; rw [sub_zero, div_lt_div_iff₀ (by linarith) hz0] at h2
    exact (hg_neg.slope_strict_mono_adjacent (mem_Iic.mpr hx0.le) (mem_Iic.mpr le_rfl) hxy hy).trans
      (by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  · exact hslope hx0 hz0
  · have h1 := hslope hx0 hy; rw [sub_zero, div_lt_div_iff₀ (by linarith) hy] at h1
    exact (show (g y - g x) / (y - x) < (g y - g 0) / (y - 0) by
      rw [sub_zero, div_lt_div_iff₀ (by linarith) hy]; nlinarith).trans
      (hg_pos.slope_strict_mono_adjacent (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz0.le) hy hyz)
end Helpers

section SymmetricClientLemma24
/-- **Lemma 2.4(a) (`\label{lem:adm schedule}`)**: `optTradeSym K γc P` is continuous. -/
private theorem continuous_optTradeSym {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) : Continuous (optTradeSym K γc P) := by
  refine continuous_iff_seqContinuous.mpr fun y y₀ hy ↦ ?_
  let n := optTradeSym K γc P; let n₀ := n y₀; let H := clientScalarPayoff K γc P
  let cP (z : ℝ) := 2 * (H z (n z) - H y₀ n₀ + |n₀| / 2)
  have hH : Continuous (fun p : ℝ × ℝ ↦ H p.1 p.2) := by
    simp only [H, clientScalarPayoff_apply]
    exact ((continuous_fst.mul continuous_snd).sub (hP.isPriceSchedule.continuous.comp
      continuous_snd)).sub (continuous_const.mul (continuous_snd.pow 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((by simpa [sub_self] using ((tendsto_const_nhds
    (x := y₀)).sub hy).abs : Tendsto (fun i ↦ |y₀ - y i|) atTop (𝓝 0)).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let M := max 0 (max (cP (y₀ + 1)) (cP (y₀ - 1)))
  have hbdd : ∀ i ≥ N, n (y i) ∈ Icc (-M) M := fun i hiN ↦ by
    have hxy := abs_le.mp (hN i hiN)
    have hstep (z : ℝ) : (z - y i) * n (y i) ≤ cP z / 2 := by
      have h1 := hP.optTradeSym_isMaxOn_scalar hK (y i) (mem_univ n₀)
      have h2 := hP.optTradeSym_isMaxOn_scalar hK z (mem_univ (n (y i)))
      simp only [clientScalarPayoff_apply, Set.mem_ofPred_eq] at h1 h2
      simp [cP, H, n]; nlinarith [le_abs_self n₀, neg_le_abs n₀]
    exact ⟨by by_contra! hlt; nlinarith [hstep (y₀ - 1), (le_max_left _ _ : 0 ≤ M),
        (le_max_right (cP (y₀ + 1)) _).trans (le_max_right 0 _ : _ ≤ M)],
      by by_contra! hlt; nlinarith [hstep (y₀ + 1), (le_max_left _ _ : 0 ≤ M),
        (le_max_left (cP (y₀ + 1)) _).trans (le_max_right 0 _ : _ ≤ M)]⟩
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hφ (eventually_ge_atTop N))
  obtain ⟨nbar, _, ψ, hψ, hnbar⟩ := isCompact_Icc.tendsto_subseq fun k ↦
    hbdd (φ (k + K₀)) (hK₀ _ (Nat.le_add_left _ _))
  have hv := hy.comp (hφ.comp (tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ K₀)
    hψ.tendsto_atTop))
  have heq : nbar = n₀ := hP.optTradeSym_unique_scalar hK fun m _ ↦ le_of_tendsto_of_tendsto
    ((hH.continuousAt (x := (y₀, m))).tendsto.comp (hv.prodMk_nhds tendsto_const_nhds))
    ((hH.continuousAt (x := (y₀, nbar))).tendsto.comp (hv.prodMk_nhds hnbar))
    (Eventually.of_forall fun _ ↦ hP.optTradeSym_isMaxOn_scalar hK _ (mem_univ m))
  exact ⟨fun k ↦ ψ k + K₀, show Tendsto _ atTop (𝓝 n₀) from heq ▸ hnbar⟩
/-- **FOC (`\label{eq:lem schedule 1d:FOC}`)**: `K γc n^P(y) + P'(n^P(y)) = y` (`n^P(y) ≠ 0`). -/
private theorem optTradeSym_foc {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {y : ℝ} (hy : optTradeSym K γc P y ≠ 0) :
    (K : ℝ) * γc * optTradeSym K γc P y + deriv P (optTradeSym K γc P y) = y := by
  have h := (((hasDerivAt_id' _).const_mul y).fun_sub (hP.isPriceSchedule.differentiableAt
    hy).hasDerivAt).fun_sub (hasDerivAt_quad ((K : ℝ) * γc / 2) (optTradeSym K γc P y))
  linarith [(hP.optTradeSym_isMaxOn_scalar hK y).isLocalMax univ_mem |>.hasDerivAt_eq_zero
    ((funext fun _ ↦ (clientScalarPayoff_apply _ _ _ _ _).symm) ▸ h)]
/-- Symmetric optimal trade size `optTradeSym K γc P` is monotone nondecreasing on `ℝ`. -/
private theorem monotone_optTradeSym {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) : Monotone (optTradeSym K γc P) := fun y₁ y₂ hy ↦ by
  rcases eq_or_lt_of_le hy with rfl | hlt; · exact le_rfl
  have h1 := hP.optTradeSym_isMaxOn_scalar hK y₁ (mem_univ (optTradeSym K γc P y₂))
  have h2 := hP.optTradeSym_isMaxOn_scalar hK y₂ (mem_univ (optTradeSym K γc P y₁))
  simp only [clientScalarPayoff_apply, Set.mem_ofPred_eq] at h1 h2
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr hlt))
/-- **Lemma 2.4(b) (`\label{lem:adm schedule}`)**: finite trading thresholds `aP ≤ bP`. -/
private theorem exists_trade_thresholds {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) :
    ∃ aP bP : ℝ, aP ≤ bP ∧ {y : ℝ | optTradeSym K γc P y ≠ 0} = Set.Iio aP ∪ Set.Ioi bP ∧
      (∀ y < aP, optTradeSym K γc P y < 0) ∧ (∀ y ∈ Set.Icc aP bP, optTradeSym K γc P y = 0) ∧
      (∀ y > bP, 0 < optTradeSym K γc P y) := by
  let H0 := -P (optTradeSym K γc P 0) - (K : ℝ) * γc / 2 * optTradeSym K γc P 0 ^ 2
  let yL := min (-1 : ℝ) (-(P (-1) + (K : ℝ) * γc / 2 + H0 + 1))
  let yR := max (1 : ℝ) (P 1 + (K : ℝ) * γc / 2 + H0 + 1)
  have hyL : yL < 0 := (min_le_left _ _).trans_lt (by norm_num)
  have hyR : 0 < yR := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hH0 : H0 = -P (optTradeSym K γc P 0) - (K : ℝ) * γc / 2 * optTradeSym K γc P 0 ^ 2 := rfl
  have hnL : optTradeSym K γc P yL < 0 := lt_of_not_ge fun hge ↦ by
    have h1 := hP.optTradeSym_isMaxOn_scalar hK yL (mem_univ (-1))
    have h3 := hP.optTradeSym_isMaxOn_scalar hK 0 (mem_univ (optTradeSym K γc P yL))
    simp only [clientScalarPayoff_apply, zero_mul, zero_sub, Set.mem_ofPred_eq] at h1 h3
    linarith [hH0, min_le_right (-1 : ℝ) (-(P (-1) + (K : ℝ) * γc / 2 + H0 + 1)),
      mul_nonpos_of_nonpos_of_nonneg hyL.le hge]
  have hnR : 0 < optTradeSym K γc P yR := lt_of_not_ge fun hle ↦ by
    have h1 := hP.optTradeSym_isMaxOn_scalar hK yR (mem_univ 1)
    have h3 := hP.optTradeSym_isMaxOn_scalar hK 0 (mem_univ (optTradeSym K γc P yR))
    simp only [clientScalarPayoff_apply, zero_mul, zero_sub, Set.mem_ofPred_eq] at h1 h3
    linarith [hH0, le_max_right (1 : ℝ) (P 1 + (K : ℝ) * γc / 2 + H0 + 1),
      mul_nonpos_of_nonneg_of_nonpos hyR.le hle]
  let S₀ : Set ℝ := {y : ℝ | optTradeSym K γc P y = 0}
  obtain ⟨y₀, _, hy₀⟩ := intermediate_value_Icc (hyL.le.trans hyR.le)
    (continuous_optTradeSym hK hP).continuousOn ⟨hnL.le, hnR.le⟩
  have hmono := monotone_optTradeSym hK hP
  have hB : BddBelow S₀ := ⟨yL, fun _ (hy : optTradeSym K γc P _ = 0) ↦
    not_lt.mp fun h ↦ (hmono h.le).not_gt (hy ▸ hnL)⟩
  have hA : BddAbove S₀ := ⟨yR, fun _ (hy : optTradeSym K γc P _ = 0) ↦
    not_lt.mp fun h ↦ (hmono h.le).not_gt (hy ▸ hnR)⟩
  have hcl : IsClosed S₀ := isClosed_singleton.preimage (continuous_optTradeSym hK hP)
  let aP := sInf S₀; let bP := sSup S₀
  have haP := hcl.csInf_mem ⟨y₀, hy₀⟩ hB; have hbP := hcl.csSup_mem ⟨y₀, hy₀⟩ hA
  have hS₀ : S₀ = Icc aP bP := Set.ext fun y ↦ ⟨fun hy ↦ ⟨csInf_le hB hy, le_csSup hA hy⟩,
    fun hy ↦ le_antisymm ((hmono hy.2).trans hbP.le) (haP.ge.trans (hmono hy.1))⟩
  refine ⟨aP, bP, le_csSup hA haP, Set.ext fun y ↦ by
    change y ∉ S₀ ↔ _; rw [hS₀, mem_Icc, not_and_or, not_le, not_le]; rfl,
    fun y hy ↦ lt_of_le_of_ne ((hmono hy.le).trans haP.le) fun hz ↦
      (hS₀ ▸ (show y ∈ S₀ from hz)).1.not_gt hy, fun _ hy ↦ hS₀.symm.subset hy,
    fun y hy ↦ lt_of_le_of_ne (hbP.ge.trans (hmono hy.le)) fun hz ↦
      (hS₀ ▸ (show y ∈ S₀ from hz.symm)).2.not_gt hy⟩
private lemma strictMonoOn_open_of_ne_zero {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {s : Set ℝ} (ho : IsOpen s) (hc : s.OrdConnected)
    (hne : ∀ y ∈ s, optTradeSym K γc P y ≠ 0) : StrictMonoOn (optTradeSym K γc P) s := by
  have hm := monotone_optTradeSym hK hP
  refine strictMonoOn_of_local hc fun x hx ↦ ⟨s, ho.mem_nhds hx,
    fun y hy h ↦ lt_of_le_of_ne (hm h.le) fun he ↦ h.ne (by
      linarith [he ▸ optTradeSym_foc hK hP (hne y hy), optTradeSym_foc hK hP (hne x hx)]),
    fun y hy h ↦ lt_of_le_of_ne (hm h.le) fun he ↦ h.ne (by
      linarith [he ▸ optTradeSym_foc hK hP (hne x hx), optTradeSym_foc hK hP (hne y hy)])⟩
/-- **Lemma 2.4(c) (`\label{lem:adm schedule}`)**: `optTradeSym` strictly increases off `0`. -/
private theorem strictMonoOn_optTradeSym {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) :
    StrictMonoOn (optTradeSym K γc P) {y : ℝ | optTradeSym K γc P y ≠ 0} := by
  obtain ⟨_, _, _, htrade, hneg, _, hpos⟩ := exists_trade_thresholds hK hP; rw [htrade]
  rintro y₁ (h | h) y₂ (k | k) hlt
  · exact strictMonoOn_open_of_ne_zero hK hP isOpen_Iio ordConnected_Iio
      (fun _ h ↦ (hneg _ h).ne) h k hlt
  · exact (hneg y₁ h).trans (hpos y₂ k)
  · linarith [mem_Ioi.mp h, mem_Iio.mp k]
  · exact strictMonoOn_open_of_ne_zero hK hP isOpen_Ioi ordConnected_Ioi
      (fun _ h ↦ (hpos _ h).ne') h k hlt
/-- **Lemma 2.4(c)**: `optTradeSym K γc P y → -∞` as `y → -∞`. -/
private theorem tendsto_optTradeSym_atBot {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) : Tendsto (optTradeSym K γc P) atBot atBot := by
  let n := optTradeSym K γc P; obtain ⟨aP, _, _, _, hneg, _, _⟩ := exists_trade_thresholds hK hP
  have hmono := monotone_optTradeSym hK hP; by_contra hnt
  obtain ⟨M, hM⟩ : ∃ M, ∀ N, ∃ y ≤ N, M < n y := by simpa [tendsto_atBot_atBot] using hnt
  have hbdd : BddBelow (range n) :=
    ⟨M, fun _ ⟨y, hy⟩ ↦ let ⟨_, ha, hMa⟩ := hM y; hy ▸ hMa.le.trans (hmono ha)⟩
  have ht := tendsto_atBot_ciInf hmono hbdd; let L := ⨅ y, n y
  have hL : L < 0 := (ciInf_le hbdd (aP - 1)).trans_lt (hneg (aP - 1) (by linarith))
  have hid : Tendsto (fun y : ℝ ↦ y) atBot (𝓝 ((K : ℝ) * γc * L + deriv P L)) :=
    ((tendsto_const_nhds.mul ht).add ((hP.isPriceSchedule.continuousOn_deriv.continuousAt
      (isOpen_compl_singleton.mem_nhds hL.ne)).tendsto.comp ht)).congr'
      ((eventually_lt_atBot aP).mono fun y hy ↦ optTradeSym_foc hK hP (hneg y hy).ne)
  linarith [le_of_tendsto hid (eventually_le_atBot ((K : ℝ) * γc * L + deriv P L - 1))]
/-- **Lemma 2.4(c)**: `optTradeSym K γc P y → +∞` as `y → +∞`. -/
private theorem tendsto_optTradeSym_atTop {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) : Tendsto (optTradeSym K γc P) atTop atTop := by
  let n := optTradeSym K γc P; obtain ⟨_, bP, _, _, _, _, hpos⟩ := exists_trade_thresholds hK hP
  have hmono := monotone_optTradeSym hK hP; by_contra hnt
  obtain ⟨M, hM⟩ : ∃ M, ∀ N, ∃ y ≥ N, n y < M := by simpa [tendsto_atTop_atTop] using hnt
  have hbdd : BddAbove (range n) :=
    ⟨M, fun _ ⟨y, hy⟩ ↦ let ⟨_, ha, haM⟩ := hM y; hy ▸ (hmono ha).trans haM.le⟩
  have ht := tendsto_atTop_ciSup hmono hbdd; let L := ⨆ y, n y
  have hL : 0 < L := (hpos (bP + 1) (by linarith)).trans_le (le_ciSup hbdd (bP + 1))
  have hid : Tendsto (fun y : ℝ ↦ y) atTop (𝓝 ((K : ℝ) * γc * L + deriv P L)) :=
    ((tendsto_const_nhds.mul ht).add ((hP.isPriceSchedule.continuousOn_deriv.continuousAt
      (isOpen_compl_singleton.mem_nhds hL.ne')).tendsto.comp ht)).congr'
      ((eventually_gt_atTop bP).mono fun y hy ↦ optTradeSym_foc hK hP (hpos y hy).ne')
  linarith [ge_of_tendsto hid (eventually_ge_atTop ((K : ℝ) * γc * L + deriv P L + 1))]
/-- **Lemma 2.4(c)**: `optTradeSym K γc P y → 0` as `y ↑ aP`. -/
private theorem tendsto_optTradeSym_leftThreshold {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {aP : ℝ} (ha : optTradeSym K γc P aP = 0) :
    Tendsto (optTradeSym K γc P) (𝓝[<] aP) (𝓝 0) :=
  ha ▸ (continuous_optTradeSym hK hP).continuousWithinAt
/-- **Lemma 2.4(c)**: `optTradeSym K γc P y → 0` as `y ↓ bP`. -/
private theorem tendsto_optTradeSym_rightThreshold {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {bP : ℝ} (hb : optTradeSym K γc P bP = 0) :
    Tendsto (optTradeSym K γc P) (𝓝[>] bP) (𝓝 0) :=
  hb ▸ (continuous_optTradeSym hK hP).continuousWithinAt
/-- **Lemma 2.4(c)**: the image of the active trading set under `optTradeSym` is `ℝ \ {0}`. -/
private theorem image_optTradeSym_tradeSet {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) :
    optTradeSym K γc P '' {y : ℝ | optTradeSym K γc P y ≠ 0} = ({0}ᶜ : Set ℝ) := by
  ext m; refine ⟨fun ⟨_, hy, hym⟩ ↦ hym ▸ hy, fun hm ↦ ?_⟩
  obtain ⟨aP, bP, hab, _, _, hzero, _⟩ := exists_trade_thresholds hK hP
  have hcont := continuous_optTradeSym hK hP; have hmono := monotone_optTradeSym hK hP
  rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
  · obtain ⟨yL, hyL⟩ := ((tendsto_optTradeSym_atBot hK hP).eventually
        (eventually_le_atBot m)).exists
    exact (intermediate_value_Icc (not_lt.mp fun h ↦ (hmono h.le).not_gt ((hzero aP
      ⟨le_rfl, hab⟩) ▸ hyL.trans_lt hm_neg)) hcont.continuousOn ⟨hyL, (hzero aP ⟨le_rfl, hab⟩) ▸
      hm_neg.le⟩).elim fun y ⟨_, hy⟩ ↦ ⟨y, by simpa [hy] using hm, hy⟩
  · obtain ⟨yR, hyR⟩ := ((tendsto_optTradeSym_atTop hK hP).eventually
        (eventually_ge_atTop m)).exists
    exact (intermediate_value_Icc (not_lt.mp fun h ↦ (hmono h.le).not_gt ((hzero bP
      ⟨hab, le_rfl⟩) ▸ hm_pos.trans_le hyR)) hcont.continuousOn ⟨(hzero bP ⟨hab, le_rfl⟩) ▸
      hm_pos.le, hyR⟩).elim fun y ⟨_, hy⟩ ↦ ⟨y, by simpa [hy] using hm, hy⟩
/-- **Lemma 2.4 (`\label{lem:adm schedule}`, `July26.tex:214-227`)**: bundled characterization. -/
private theorem lem_adm_schedule {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K) (hP : IsAdmissible K γc P) :
    Continuous (optTradeSym K γc P) ∧
      ∃ aP bP : ℝ, aP ≤ bP ∧ {y : ℝ | optTradeSym K γc P y ≠ 0} = Iio aP ∪ Ioi bP ∧
        StrictMonoOn (optTradeSym K γc P) {y : ℝ | optTradeSym K γc P y ≠ 0} ∧
        optTradeSym K γc P '' {y : ℝ | optTradeSym K γc P y ≠ 0} = ({0}ᶜ : Set ℝ) ∧
        Tendsto (optTradeSym K γc P) atBot atBot ∧ Tendsto (optTradeSym K γc P) (𝓝[<] aP) (𝓝 0) ∧
        Tendsto (optTradeSym K γc P) (𝓝[>] bP) (𝓝 0) ∧
        Tendsto (optTradeSym K γc P) atTop atTop := by
  obtain ⟨aP, bP, hab, htrade, _, hzero, _⟩ := exists_trade_thresholds hK hP
  exact ⟨continuous_optTradeSym hK hP, aP, bP, hab, htrade, strictMonoOn_optTradeSym hK hP,
    image_optTradeSym_tradeSet hK hP, tendsto_optTradeSym_atBot hK hP,
    tendsto_optTradeSym_leftThreshold hK hP (hzero aP ⟨le_rfl, hab⟩),
    tendsto_optTradeSym_rightThreshold hK hP (hzero bP ⟨hab, le_rfl⟩),
    tendsto_optTradeSym_atTop hK hP⟩
/-- Left inverse cancellation: `n^P(K γc n + P'(n)) = n` for every `n ≠ 0`. -/
private theorem optTradeSym_symMarginal_cancel {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) :
    optTradeSym K γc P ((K : ℝ) * γc * n + deriv P n) = n := by
  obtain ⟨y, hy, rfl⟩ := (image_optTradeSym_tradeSet hK hP).ge hn; rw [optTradeSym_foc hK hP hy]
/-- Right inverse cancellation on `{y | n^P(y) ≠ 0}`. -/
private theorem symMarginal_optTradeSym_cancel {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {y : ℝ} (hy : optTradeSym K γc P y ≠ 0) :
    (K : ℝ) * γc * optTradeSym K γc P y + deriv P (optTradeSym K γc P y) = y :=
  optTradeSym_foc hK hP hy
/-- The marginal cost `n ↦ K γc n + P'(n)` is strictly increasing on `ℝ \ {0}`. -/
private theorem strictMonoOn_symMarginal {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) :
    StrictMonoOn (fun n : ℝ ↦ (K : ℝ) * γc * n + deriv P n) ({0}ᶜ) := fun n₁ hn₁ n₂ hn₂ hlt ↦ by
  by_contra! hle; linarith [monotone_optTradeSym hK hP hle,
    optTradeSym_symMarginal_cancel hK hP hn₁, optTradeSym_symMarginal_cancel hK hP hn₂]
private lemma strictMonoOn_symMarginal_one {γc : ℝ} {P : ℝ → ℝ} (hP : IsAdmissible 1 γc P) :
    StrictMonoOn (fun n : ℝ ↦ γc * n + deriv P n) ({0}ᶜ) := by
  simpa only [Nat.cast_one, one_mul] using strictMonoOn_symMarginal (K := 1) le_rfl hP
end SymmetricClientLemma24

section SymmetricHessianAndAdmissibility
/-- Symmetric client Hessian matrix `γc * 1 1ᵀ + d * I` (`July26.tex:597`). -/
private noncomputable def symHessianMatrix (K : ℕ) (γc d : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  γc • Matrix.of (fun _ _ ↦ 1) + Matrix.diagonal (fun _ ↦ d)
private theorem symHessianMatrix_def (K : ℕ) (γc d : ℝ) :
    symHessianMatrix K γc d = γc • Matrix.of (fun _ _ ↦ 1) + Matrix.diagonal (fun _ ↦ d) := by rfl
@[simp] private theorem symHessianMatrix_apply (K : ℕ) (γc d : ℝ) (i j : Fin K) :
    symHessianMatrix K γc d i j = γc + if i = j then d else 0 := by
  simp [symHessianMatrix_def, Matrix.diagonal]
private lemma symHessianMatrix_mulVec_apply (K : ℕ) (γc d : ℝ) (v : Fin K → ℝ) (i : Fin K) :
    (symHessianMatrix K γc d *ᵥ v) i = γc * ∑ j, v j + d * v i := by
  simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
private lemma symHessianMatrix_dotProduct_mulVec (K : ℕ) (γc d : ℝ) (v : Fin K → ℝ) :
    v ⬝ᵥ (symHessianMatrix K γc d *ᵥ v) = ∑ k, v k * (d * v k) + γc * (∑ k, v k) * ∑ k, v k := by
  simp only [dotProduct, symHessianMatrix_mulVec_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]; ring
/-- Constant vectors are eigenvectors of `symHessianMatrix K γc d` with eigenvalue `K γc + d`. -/
private theorem symHessianMatrix_mulVec_const (K : ℕ) (γc d c : ℝ) :
    symHessianMatrix K γc d *ᵥ (fun _ ↦ c) = fun _ ↦ ((K : ℝ) * γc + d) * c := by
  ext i; simp [symHessianMatrix_mulVec_apply]; ring
/-- Zero-sum vectors are eigenvectors of `symHessianMatrix K γc d` with eigenvalue `d`. -/
private theorem symHessianMatrix_mulVec_sum_zero {K : ℕ} (γc d : ℝ) {v : Fin K → ℝ}
    (hv : ∑ k, v k = 0) : symHessianMatrix K γc d *ᵥ v = d • v := by
  ext i; simp [symHessianMatrix_mulVec_apply, hv]
/-- Second-order condition (`July26.tex:597`): `symHessianMatrix K γc (P''(n))` is PSD. -/
private theorem posSemidef_symHessianMatrix_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 1 ≤ K)
    (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) :
    (symHessianMatrix K γc (deriv (deriv P) n)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [eq_comm]) fun v ↦ ?_
  let y := (K : ℝ) * γc * n + deriv P n; let δ := |n| / (1 + ∑ k, |v k|)
  let φ (t : ℝ) := clientPayoffSym K γc P y (fun k ↦ n + t * v k)
  let φ' (t : ℝ) :=
    y * (∑ k, v k) - ∑ k, v k * deriv P (n + t * v k) - γc * (∑ k, v k) * ∑ k, (n + t * v k)
  have hδ : 0 < δ := by positivity
  have hnz (t : ℝ) (ht : t ∈ Ioo (-δ) δ) (k : Fin K) : n + t * v k ≠ 0 := fun hz ↦ by
    have h1 : |t * v k| ≤ δ * ∑ j, |v j| := (abs_mul t _).symm ▸ mul_le_mul (abs_lt.mpr ht).le
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ k)) (abs_nonneg _) hδ.le
    have h2 := mul_lt_mul_of_pos_left (lt_one_add (∑ j, |v j|)) hδ
    rw [div_mul_cancel₀ _ (by positivity), eq_neg_of_add_eq_zero_left hz, abs_neg] at h2; linarith
  have ha (t : ℝ) (k : Fin K) : HasDerivAt (fun s ↦ n + s * v k) (v k) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (v k)).const_add n
  have hφ (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : HasDerivAt φ (φ' t) t := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ ha t k
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ by
      simpa only [Function.comp_def, mul_comm] using
        (hP.isPriceSchedule.differentiableAt (hnz t ht k)).hasDerivAt.comp t (ha t k)
    simpa only [φ, φ', clientPayoffSym_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      show (γc / 2) * (2 * (∑ k, (n + t * v k)) * ∑ k, v k) =
        γc * (∑ k, v k) * ∑ k, (n + t * v k) by ring] using
      ((hs.const_mul y).fun_sub h2).fun_sub ((hs.fun_pow 2).const_mul (γc / 2))
  have hφ' : HasDerivAt φ' (-(v ⬝ᵥ symHessianMatrix K γc (deriv (deriv P) n) *ᵥ v)) 0 := by
    have hdp := ((hP.isPriceSchedule.contDiffOn_deriv.differentiableOn
      one_ne_zero).differentiableAt (isOpen_compl_singleton.mem_nhds hn)).hasDerivAt
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ by
      simpa only [Function.comp_def, zero_mul, add_zero] using
        ((by simpa using hdp : HasDerivAt (deriv P) (deriv (deriv P) n) (n + 0 * v k)).comp 0
          (ha 0 k)).const_mul (v k)
    refine (((hasDerivAt_const (0 : ℝ) (y * ∑ k, v k)).fun_sub h2).fun_sub
      ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ ha 0 k).const_mul (γc * ∑ k, v k))).congr_deriv ?_
    rw [symHessianMatrix_dotProduct_mulVec]; ring
  have hmax_φ : IsMaxOn φ univ 0 := fun t _ ↦ by
    simpa only [φ, zero_mul, add_zero, Set.mem_ofPred_eq] using optTradeSym_symMarginal_cancel
      hK hP hn ▸ hP.isMaxOn_optTradeSym hK y (mem_univ (fun k ↦ n + t * v k))
  simpa only [star_trivial] using neg_nonpos.mp (nonpos_second_deriv_of_isMaxOn hδ hmax_φ hφ hφ')
/-- **Second-order condition (`July26.tex:599`)**: for `K ≥ 2` and `n ≠ 0`, `0 ≤ P''(n)`. -/
private theorem nonneg_secondDeriv_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K)
    (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) : 0 ≤ deriv (deriv P) n := by
  let d := deriv (deriv P) n; let k0 : Fin K := ⟨0, by omega⟩; let k1 : Fin K := ⟨1, by omega⟩
  let v : Fin K → ℝ := fun k ↦ (if k = k0 then 1 else 0) - (if k = k1 then 1 else 0)
  have hdot : v ⬝ᵥ (symHessianMatrix K γc d *ᵥ v) = 2 * d := by
    rw [symHessianMatrix_mulVec_sum_zero γc _ (by simp [v, Finset.sum_sub_distrib])]
    have hsq (k : Fin K) : v k * (d * v k) =
        (if k = k0 then d else 0) + (if k = k1 then d else 0) := by
      by_cases h0 : k = k0 <;> by_cases h1 : k = k1 <;> simp_all [v, k0, k1]
    simp [dotProduct, hsq, Finset.sum_add_distrib, two_mul]
  linarith [show 0 ≤ v ⬝ᵥ (symHessianMatrix K γc d *ᵥ v) by simpa using
    (posSemidef_symHessianMatrix_of_isAdmissible (by omega) hP hn).dotProduct_mulVec_nonneg v]
private lemma sum_swap_two_eq {K : ℕ} {k0 k1 : Fin K} (hk01 : k0 ≠ k1) {n₁ n₂ nbar : ℝ}
    (g : ℝ → ℝ) (hg : g n₁ + g n₂ = 2 * g nbar) : ∑ k : Fin K,
      g (if k = k0 then n₁ else if k = k1 then n₂ else nbar) = ∑ _k : Fin K, g nbar := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp [show ∀ k : Fin K, g (if k = k0 then n₁ else if k = k1 then n₂ else nbar) - g nbar =
    (if k = k0 then g n₁ - g nbar else 0) + (if k = k1 then g n₂ - g nbar else 0) from
    fun k ↦ by split_ifs <;> simp_all, Finset.sum_add_distrib]; linarith
private lemma strictConvexOn_of_isAdmissible_two_le {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K)
    (hP : IsAdmissible K γc P) : StrictConvexOn ℝ Set.univ P := by
  have hPs := hP.isPriceSchedule
  have hmono {s : Set ℝ} (hcv : Convex ℝ s) (hnz : s ⊆ ({0}ᶜ)) : MonotoneOn (deriv P) s :=
    monotoneOn_of_deriv_nonneg hcv (hPs.continuousOn_deriv.mono hnz) (fun _ hx ↦
      ((hPs.contDiffOn_deriv.differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds (hnz (interior_subset hx)))).differentiableWithinAt)
      fun _ hx ↦ nonneg_secondDeriv_of_isAdmissible hK hP (hnz (interior_subset hx))
  have hmp := hmono (convex_Ioi 0) fun _ h ↦ (mem_Ioi.mp h).ne'
  have hmn := hmono (convex_Iio 0) fun _ h ↦ (mem_Iio.mp h).ne
  have hno_flat {n₁ n₂ : ℝ} (hlt : n₁ < n₂) (hs : 0 < n₁ ∨ n₂ < 0) : deriv P n₁ < deriv P n₂ := by
    refine lt_of_le_of_ne (hs.elim (fun h ↦ hmp h (h.trans hlt) hlt.le) fun h ↦
      hmn (hlt.trans h) h hlt.le) fun heq ↦ ?_
    let nbar := (n₁ + n₂) / 2; have hnbar : nbar ≠ 0 := by dsimp [nbar]; rcases hs <;> linarith
    have hseg {a b : ℝ} (ha : n₁ ≤ a) (hab : a < b) (hb : b ≤ n₂) :
        P b - P a = deriv P n₁ * (b - a) := by
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P hab hPs.continuous.continuousOn fun t ht ↦
        (hPs.differentiableAt (by rcases hs <;> linarith [ht.1, ht.2])).differentiableWithinAt
      have hnc := ha.trans_lt hc.1; have hcn : c < n₂ := hc.2.trans_le hb
      rw [← (le_antisymm (heq ▸ hs.elim (fun h ↦ hmp (h.trans hnc) (h.trans hlt) (le_of_lt hcn))
        fun h ↦ hmn (lt_trans hcn h) h (le_of_lt hcn)) (hs.elim (fun h ↦ hmp h (h.trans hnc)
        hnc.le) fun h ↦ hmn (hlt.trans h) (lt_trans hcn h) hnc.le) : deriv P c = deriv P n₁),
        hce, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    have hbar : n₁ < nbar ∧ nbar < n₂ := by dsimp [nbar]; constructor <;> linarith
    have h1 := hseg (a := n₁) (b := nbar) le_rfl hbar.1 hbar.2.le
    have h2 := hseg (a := nbar) (b := n₂) hbar.1.le hbar.2 le_rfl
    have hP_mid : P n₁ + P n₂ = 2 * P nbar := by
      rw [show nbar - n₁ = n₂ - nbar by dsimp [nbar]; ring] at h1; linarith
    let y := (K : ℝ) * γc * nbar + deriv P nbar; let k0 : Fin K := ⟨0, by omega⟩
    let w : Fin K → ℝ := fun k ↦ if k = k0 then n₁ else if k = ⟨1, by omega⟩ then n₂ else nbar
    have heq_J : clientPayoffSym K γc P y w = clientPayoffSym K γc P y (fun _ ↦ nbar) := by
      have hw_sum : ∑ k : Fin K, w k = ∑ _ : Fin K, nbar :=
        sum_swap_two_eq (by simp [k0, Fin.ext_iff]) id (by dsimp [nbar]; ring)
      have hPw_sum : ∑ k : Fin K, P (w k) = ∑ _ : Fin K, P nbar :=
        sum_swap_two_eq (by simp [k0, Fin.ext_iff]) P hP_mid
      rw [clientPayoffSym_apply, clientPayoffSym_apply, hw_sum, hPw_sum]
    have hy_eq := optTradeSym_symMarginal_cancel (by omega : 1 ≤ K) hP hnbar
    have hw0 := hP.optTradeSym_eq_of_isMaxOn (by omega)
      (fun u hu ↦ by rw [heq_J, ← hy_eq]; exact hP.isMaxOn_optTradeSym (by omega) y hu) k0
    dsimp [w, y] at hw0; rw [hy_eq] at hw0; dsimp [nbar] at hw0; linarith
  have hcross : ∀ t < 0, ∀ s > 0, deriv P t ≤ deriv P s := fun t ht s hs ↦ by
    obtain ⟨aP, bP, hab, _, _, hzero, _⟩ := exists_trade_thresholds (by omega : 1 ≤ K) hP
    have h0 (n : ℝ) : aP * n - P n - ((K : ℝ) * γc / 2) * n ^ 2 ≤ 0 := by
      simpa [hzero aP ⟨le_rfl, hab⟩, hPs.map_zero] using
        hP.optTradeSym_isMaxOn_scalar (by omega : 1 ≤ K) aP (mem_univ n)
    have hql (S : Set ℝ) : Tendsto (fun x ↦ aP - ((K : ℝ) * γc / 2) * x) (𝓝[S] 0) (𝓝 aP) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (continuousWithinAt_id (s := S) (x := 0)))
    refine le_trans (ge_of_tendsto (hql _) (eventually_of_mem (Ioo_mem_nhdsLT ht) fun x hx ↦ ?_))
      (le_of_tendsto (hql _) (eventually_of_mem (Ioo_mem_nhdsGT hs) fun x hx ↦ ?_))
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P hx.2 hPs.continuous.continuousOn
        fun u hu ↦ (hPs.differentiableAt hu.2.ne).differentiableWithinAt
      rw [hPs.map_zero, zero_sub, zero_sub, neg_div_neg_eq] at hce
      linarith [(div_le_iff_of_neg hx.2).mpr (by nlinarith [h0 x] :
        (aP - ((K : ℝ) * γc / 2) * x) * x ≤ P x), hno_flat (hx.1.trans hc.1) (Or.inr hc.2)]
    · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P hx.1 hPs.continuous.continuousOn
        fun u hu ↦ (hPs.differentiableAt hu.1.ne').differentiableWithinAt
      rw [hPs.map_zero, sub_zero, sub_zero] at hce
      linarith [(le_div_iff₀ hx.1).mpr (by nlinarith [h0 x] : (aP - ((K : ℝ) * γc / 2) * x) * x
        ≤ P x), hno_flat (hc.2.trans hx.2) (Or.inl hc.1)]
  exact strictConvexOn_univ_of_halfLines hPs.continuous (fun _ hn ↦ hPs.differentiableAt hn)
    (fun _ _ _ hy hxy ↦ hno_flat hxy (Or.inr hy))
    (fun _ hx _ _ hxy ↦ hno_flat hxy (Or.inl hx)) hcross
/-- **Lemma 2.5(a) (`\label{lem:schedules:hom}`, `July26.tex:235, 595-616`)**: for `K ≥ 2` and
`γc > 0`, `P` is admissible iff it is a strictly convex price schedule on `ℝ`. -/
private theorem isAdmissible_two_le_iff {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) :
    IsAdmissible K γc P ↔ IsPriceSchedule P ∧ StrictConvexOn ℝ Set.univ P := by
  refine ⟨fun hP ↦ ⟨hP.isPriceSchedule, strictConvexOn_of_isAdmissible_two_le hK hP⟩, ?_⟩
  rintro ⟨hPs, hconv⟩; refine isAdmissible_iff.mpr ⟨hPs, fun y ↦ ?_⟩
  have hsum_sc : StrictConvexOn ℝ Set.univ (fun v : Fin K → ℝ ↦ ∑ k, P (v k)) :=
    ⟨convex_univ, fun v _ w _ hvw a b ha hb hab ↦ let ⟨k₀, hk₀⟩ := Function.ne_iff.mp hvw
      by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_add_distrib] using Finset.sum_lt_sum (fun k _ ↦ hconv.convexOn.2 (mem_univ _)
        (mem_univ _) ha.le hb.le hab) ⟨k₀, Finset.mem_univ k₀,
        hconv.2 (mem_univ _) (mem_univ _) hk₀ ha hb hab⟩⟩
  let L : (Fin K → ℝ) →ₗ[ℝ] ℝ := ⟨⟨fun v ↦ ∑ k, v k, fun _ _ ↦ Finset.sum_add_distrib⟩,
    fun _ _ ↦ by simp [Finset.mul_sum, smul_eq_mul]⟩
  have hobj_sc : StrictConcaveOn ℝ Set.univ (clientPayoffSym K γc P y) :=
    (show clientPayoffSym K γc P y = (y • L : (Fin K → ℝ) → ℝ) - fun v : Fin K → ℝ ↦
      (∑ k, P (v k)) + (γc / 2) * (∑ k, v k) ^ 2 from funext fun v ↦ by simp [L]; ring) ▸
    ((y • L).concaveOn convex_univ).sub_strictConvexOn (hsum_sc.add_convexOn
      (((strictConvexOn_const_mul_sq (half_pos hγc)).convexOn).comp_linearMap L))
  set m := (deriv P (-1) + deriv P 1) / 2; set δ := (deriv P 1 - deriv P (-1)) / 2
  have hδ : 0 < δ := by
    have hlt := (hconv.deriv_lt_slope (mem_univ (-1)) (mem_univ 1) (by norm_num)
      (hPs.differentiableAt (by norm_num))).trans (hconv.slope_lt_deriv (mem_univ (-1))
      (mem_univ 1) (by norm_num) (hPs.differentiableAt (by norm_num)))
    dsimp [δ]; linarith
  let C := max (-(P (-1) + deriv P (-1))) (-(P 1 - deriv P 1))
  have hP_lin (n : ℝ) : m * n + δ * |n| - C ≤ P n := by
    rcases le_or_gt n 0 with hn | hn
    · have ht := convexOn_tangent_le hconv.convexOn (-1) (hPs.differentiableAt (by norm_num)) n
      rw [abs_of_nonpos hn]; dsimp [m, δ]; linarith [(le_max_left _ _ : _ ≤ C)]
    · have ht := convexOn_tangent_le hconv.convexOn 1 (hPs.differentiableAt (by norm_num)) n
      rw [abs_of_pos hn]; dsimp [m, δ]; linarith [(le_max_right _ _ : _ ≤ C)]
  have hcoerc (v : Fin K → ℝ) :
      clientPayoffSym K γc P y v ≤ (y - m) ^ 2 / (2 * γc) + (K : ℝ) * C - δ * ∑ k, |v k| := by
    have hPsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun k _ ↦ hP_lin (v k)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, clientPayoffSym_apply] at hPsum ⊢
    linarith [quad_upper_bound hγc (∑ k, v k) (y - m)]
  set R := max 0 (((y - m) ^ 2 / (2 * γc) + (K : ℝ) * C + 1) / δ)
  have hR : 0 ≤ R := le_max_left _ _
  let B : Set (Fin K → ℝ) := pi univ fun _ ↦ Icc (-R) R
  have h0_mem : (0 : Fin K → ℝ) ∈ B := fun _ _ ↦ ⟨neg_nonpos.mpr hR, hR⟩
  have hcont_J : Continuous (clientPayoffSym K γc P y) :=
    have hS := continuous_sum_apply id continuous_id (K := K)
    (funext (clientPayoffSym_apply K γc P y)).symm ▸ ((continuous_const.mul hS).sub
      (continuous_sum_apply P hPs.continuous)).sub (continuous_const.mul (hS.pow 2))
  obtain ⟨vstar, _, hvstar_max⟩ := (isCompact_univ_pi fun _ ↦
    isCompact_Icc).exists_isMaxOn ⟨0, h0_mem⟩ hcont_J.continuousOn
  have hvstar_glob : IsMaxOn (clientPayoffSym K γc P y) univ vstar := fun v _ ↦ by
    by_cases hvB : v ∈ B; · exact hvstar_max hvB
    obtain ⟨k, hk⟩ : ∃ k : Fin K, R < |v k| := by
      by_contra! hle; exact hvB fun k _ ↦ abs_le.mp (hle k)
    dsimp only [Set.mem_ofPred_eq]
    linarith [hcoerc v, (by simpa [hPs.map_zero] using hvstar_max h0_mem :
        (0 : ℝ) ≤ clientPayoffSym K γc P y vstar), mul_lt_mul_of_pos_left (((le_max_right 0
      _).trans_lt hk).trans_le (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j))
      (Finset.mem_univ k))) hδ, mul_div_cancel₀ ((y - m) ^ 2 / (2 * γc) + (K : ℝ) * C + 1)
      hδ.ne']
  exact ⟨vstar, hvstar_glob, fun w hw ↦
    hobj_sc.eq_of_isMaxOn hw hvstar_glob (mem_univ w) (mem_univ vstar)⟩
/-- **Lemma 2.5(b) (`\label{lem:schedules:hom}`)**: admissibility criterion for `K = 1`. -/
private theorem isAdmissible_one_iff {γc : ℝ} {P : ℝ → ℝ} : IsAdmissible 1 γc P ↔ IsPriceSchedule P ∧
    StrictConvexOn ℝ Set.univ (fun n ↦ (γc / 2) * n ^ 2 + P n) ∧
    Tendsto (fun n ↦ γc * n + deriv P n) atBot atBot ∧
    Tendsto (fun n ↦ γc * n + deriv P n) atTop atTop := by
  let Q : ℝ → ℝ := fun n ↦ (γc / 2) * n ^ 2 + P n; constructor
  · intro hP; have hPs := hP.isPriceSchedule; have hsm := strictMonoOn_symMarginal_one hP
    have hQd {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a < b) : deriv Q a < deriv Q b := by
      rw [(hasDerivAt_symQ hPs ha).deriv, (hasDerivAt_symQ hPs hb).deriv]; exact hsm ha hb hab
    have hQ_conv : StrictConvexOn ℝ Set.univ Q := strictConvexOn_univ_of_halfLines
      ((continuous_const.mul (continuous_pow 2)).add hPs.continuous) (fun _ hn ↦
      (hasDerivAt_symQ hPs hn).differentiableAt) (fun _ hx _ hy ↦ hQd (mem_Iio.mp hx).ne
      (mem_Iio.mp hy).ne) (fun _ hx _ hy ↦ hQd (mem_Ioi.mp hx).ne' (mem_Ioi.mp hy).ne')
      fun _ ht _ hs ↦ (hQd ht.ne hs.ne' (ht.trans hs)).le
    obtain ⟨aP, bP, _, _, hneg, _, hpos⟩ := exists_trade_thresholds (K := 1) le_rfl hP
    refine ⟨hPs, hQ_conv, tendsto_atBot_atBot.mpr fun M ↦ ?_, tendsto_atTop_atTop.mpr fun M ↦ ?_⟩
    · let n₀ := optTradeSym 1 γc P (min M (aP - 1))
      have hn₀ : n₀ < 0 := hneg _ ((min_le_right _ _).trans_lt (by linarith))
      exact ⟨n₀, fun n hn ↦ (hsm.monotoneOn (hn.trans_lt hn₀).ne hn₀.ne hn).trans
        ((by simpa using optTradeSym_foc (K := 1) le_rfl hP hn₀.ne :
          γc * n₀ + deriv P n₀ = _).le.trans (min_le_left _ _))⟩
    · let n₀ := optTradeSym 1 γc P (max M (bP + 1))
      have hn₀ : 0 < n₀ := hpos _ ((by linarith : bP < bP + 1).trans_le (le_max_right _ _))
      exact ⟨n₀, fun n hn ↦ (le_max_left _ _).trans ((show γc * n₀ + deriv P n₀ = max M (bP + 1)
        from by simpa using optTradeSym_foc (K := 1) le_rfl hP hn₀.ne').symm.le.trans
        (hsm.monotoneOn hn₀.ne' (hn₀.trans_le hn).ne' hn))⟩
  · rintro ⟨hPs, hQ_conv, hbot, htop⟩; refine isAdmissible_iff.mpr ⟨hPs, fun y ↦ ?_⟩
    obtain ⟨n₁, _, hn₁_top⟩ :=
      ((eventually_ge_atTop (1 : ℝ)).and (htop.eventually (eventually_ge_atTop (y + 1)))).exists
    obtain ⟨n₂, _, hn₂_bot⟩ :=
      ((eventually_le_atBot (-1 : ℝ)).and (hbot.eventually (eventually_le_atBot (y - 1)))).exists
    let obj : ℝ → ℝ := fun n ↦ y * n - Q n
    obtain ⟨nstar, _, hnstar_max⟩ := (isCompact_Icc (a := n₂) (b := n₁)).exists_isMaxOn
      ⟨n₂, le_rfl, by linarith⟩ ((continuous_const.mul continuous_id).sub
        ((continuous_const.mul (continuous_pow 2)).add hPs.continuous)).continuousOn
    have htan (n x₀ : ℝ) (hx₀ : x₀ ≠ 0) :
        obj n ≤ obj x₀ + (y - (γc * x₀ + deriv P x₀)) * (n - x₀) := by
      have hd := hasDerivAt_symQ (γc := γc) hPs hx₀
      have hs := convexOn_tangent_le hQ_conv.convexOn x₀ hd.differentiableAt n
      rw [hd.deriv] at hs; dsimp only [obj, Q] at *; linarith
    have hnstar_glob : IsMaxOn obj univ nstar := fun n _ ↦
      if hlt : n < n₂ then (by nlinarith [htan n n₂ (by linarith)] : obj n ≤ obj n₂).trans
        (hnstar_max ⟨le_rfl, by linarith⟩)
      else if hgt : n₁ < n then (by nlinarith [htan n n₁ (by linarith)] : obj n ≤ obj n₁).trans
        (hnstar_max ⟨by linarith, le_rfl⟩)
      else hnstar_max ⟨not_lt.mp hlt, not_lt.mp hgt⟩
    have hobj_sc : StrictConcaveOn ℝ Set.univ obj :=
      (show obj = (LinearMap.mul ℝ ℝ y : ℝ → ℝ) - Q from by ext n; simp [obj]) ▸
        ((LinearMap.mul ℝ ℝ y).concaveOn convex_univ).sub_strictConvexOn hQ_conv
    have hval (w : Fin 1 → ℝ) : clientPayoffSym 1 γc P y w = obj (w 0) := by simp [obj, Q]; ring
    refine ⟨fun _ ↦ nstar,
      fun v _ ↦ by simpa only [hval, Set.mem_ofPred_eq] using hnstar_glob (mem_univ (v 0)),
      fun w hw ↦ funext fun k ↦ Subsingleton.elim k 0 ▸ hobj_sc.eq_of_isMaxOn
        (fun m _ ↦ by simpa only [hval, Set.mem_ofPred_eq] using hw (mem_univ (fun _ ↦ m)))
        hnstar_glob (mem_univ _) (mem_univ _)⟩
end SymmetricHessianAndAdmissibility

section Remark26
private lemma neg_quad_isAdmissible_one {c γc : ℝ} (hc : 2 * c < γc) :
    IsAdmissible 1 γc (fun n ↦ -(c * n ^ 2)) := by
  have h0 : 0 < γc - 2 * c := by linarith
  have hq (n : ℝ) : γc * n + deriv (fun t : ℝ ↦ -(c * t ^ 2)) n = (γc - 2 * c) * n := by
    linarith [(hasDerivAt_quad c n).fun_neg.deriv]
  exact isAdmissible_one_iff.mpr ⟨isPriceSchedule_iff.mpr ⟨(continuous_const.mul
    (continuous_pow 2)).neg, by simp, (contDiff_const.mul (contDiff_id.pow 2)).neg.contDiffOn⟩,
    (show (fun n : ℝ ↦ (γc / 2) * n ^ 2 + -(c * n ^ 2)) = fun n ↦ ((γc - 2 * c) / 2) *
      n ^ 2 from funext fun _ ↦ by ring) ▸ strictConvexOn_const_mul_sq (half_pos h0),
    by simpa only [hq, id] using (tendsto_id (α := ℝ)).const_mul_atBot h0,
    by simpa only [hq, id] using (tendsto_id (α := ℝ)).const_mul_atTop h0⟩
/-- **Remark 2.6(a) (`July26.tex:242`)**: any `K ≥ 2` admissible `P` is admissible for `K = 1`. -/
private theorem isAdmissible_one_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K)
    (hγc : 0 < γc) (hP : IsAdmissible K γc P) : IsAdmissible 1 γc P := by
  obtain ⟨hPs, hconv⟩ := (isAdmissible_two_le_iff hK hγc).mp hP
  have hd {a b : ℝ} (hab : a ≤ b) (ha : a ≠ 0) (hb : b ≠ 0) : deriv P a ≤ deriv P b :=
    hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ ((hconv.deriv_lt_slope (mem_univ a)
      (mem_univ b) h (hPs.differentiableAt ha)).trans (hconv.slope_lt_deriv (mem_univ a)
      (mem_univ b) h (hPs.differentiableAt hb))).le
  refine isAdmissible_one_iff.mpr ⟨hPs,
    (strictConvexOn_const_mul_sq (half_pos hγc)).convexOn.add_strictConvexOn hconv,
    tendsto_atBot_atBot.mpr fun M ↦ ⟨min (-1) ((M - deriv P (-1)) / γc), fun n hn ↦ by
      linarith [(le_div_iff₀' hγc).mp (hn.trans (min_le_right _ _)), hd (hn.trans
        (min_le_left _ _)) (by linarith [hn.trans (min_le_left _ _)]) (by norm_num)]⟩,
    tendsto_atTop_atTop.mpr fun M ↦ ⟨max 1 ((M - deriv P 1) / γc), fun n hn ↦ by
      linarith [(div_le_iff₀' hγc).mp ((le_max_right _ _).trans hn), hd ((le_max_left _ _).trans
        hn) (by norm_num) (by linarith [(le_max_left _ _).trans hn])]⟩⟩
/-- **Remark 2.6(a)-(b) (`July26.tex:242-243`)**: for any `γc > 0`, there exists a strictly
concave price schedule admissible for `K = 1` dealer, hence inadmissible for all `K ≥ 2`. -/
private theorem exists_isAdmissible_one_strictConcave {γc : ℝ} (hγc : 0 < γc) :
    ∃ P : ℝ → ℝ, IsAdmissible 1 γc P ∧ StrictConcaveOn ℝ Set.univ P ∧
      ∀ K ≥ 2, ¬ IsAdmissible K γc P := by
  let P : ℝ → ℝ := fun n ↦ -((γc / 4) * n ^ 2); have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hConc : StrictConcaveOn ℝ Set.univ P := (show P = -(fun n : ℝ ↦ (γc / 4) * n ^ 2) from
    rfl) ▸ neg_strictConcaveOn_iff.mpr (strictConvexOn_const_mul_sq (by positivity))
  refine ⟨P, neg_quad_isAdmissible_one (c := γc / 4) (γc := γc) (by linarith), hConc,
    fun K hK hAdmK ↦ ?_⟩
  linarith [((isAdmissible_two_le_iff hK hγc).mp hAdmK).2.2 (mem_univ 0) (mem_univ 1) zero_ne_one
    hp hp (by norm_num), hConc.2 (mem_univ 0) (mem_univ 1) zero_ne_one hp hp (by norm_num)]
/-- **Remark 2.6(b)**: monopolistic admissibility is monotone in client risk aversion `γc`. -/
private theorem isAdmissible_one_mono_gamma {γc1 γc2 : ℝ} {P : ℝ → ℝ} (h12 : γc1 ≤ γc2)
    (hP : IsAdmissible 1 γc1 P) : IsAdmissible 1 γc2 P := by
  obtain ⟨hPs, hQ1, hbot1, htop1⟩ := isAdmissible_one_iff.mp hP
  refine isAdmissible_one_iff.mpr ⟨hPs, (show (fun n : ℝ ↦ (γc2 / 2) * n ^ 2 + P n) =
    (fun n ↦ ((γc2 - γc1) / 2) * n ^ 2) + fun n ↦ (γc1 / 2) * n ^ 2 + P n from funext fun _ ↦
    by simp only [Pi.add_apply]; ring) ▸ (((Even.strictConvexOn_pow (n := 2) even_two
    (by decide)).convexOn).smul (by linarith)).add_strictConvexOn hQ1,
    tendsto_atBot_atBot.mpr fun M ↦ let ⟨N, hN⟩ := tendsto_atBot_atBot.mp hbot1 M; ⟨min N 0,
      fun n hn ↦ by nlinarith [hN n (hn.trans (min_le_left _ _)), hn.trans (min_le_right _ _)]⟩,
    tendsto_atTop_atTop.mpr fun M ↦ let ⟨N, hN⟩ := tendsto_atTop_atTop.mp htop1 M; ⟨max N 0,
      fun n hn ↦ by nlinarith [hN n ((le_max_left _ _).trans hn), (le_max_right _ _).trans hn]⟩⟩
/-- **Remark 2.6(b)**: higher `γc` strictly enlarges admissible monopoly schedules (`K = 1`). -/
private theorem exists_isAdmissible_one_strict_gamma {γc1 γc2 : ℝ} (h12 : γc1 < γc2) :
    ∃ P : ℝ → ℝ, IsAdmissible 1 γc2 P ∧ ¬ IsAdmissible 1 γc1 P := by
  let P : ℝ → ℝ := fun n ↦ -(((γc1 + γc2) / 4) * n ^ 2)
  refine ⟨P, neg_quad_isAdmissible_one (c := (γc1 + γc2) / 4) (γc := γc2) (by linarith),
    fun hBad ↦ ?_⟩
  obtain ⟨_, hQ1, _⟩ := isAdmissible_one_iff.mp hBad; have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hlt := hQ1.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one hp hp (by norm_num)
  simp only [P, smul_eq_mul] at hlt; nlinarith
end Remark26

section MonopolyEstimates
/-- Left derivative limit `P'(0-)` exists for an admissible monopoly schedule (`K = 1`). -/
private theorem tendsto_deriv_left_zero_of_isAdmissible_one {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible 1 γc P) :
    Tendsto (deriv P) (𝓝[<] 0) (𝓝 (limUnder (𝓝[<] 0) (deriv P))) := by
  let q : ℝ → ℝ := fun n ↦ γc * n + deriv P n; have hsm := strictMonoOn_symMarginal_one hP
  have hd : Tendsto (deriv P) (𝓝[<] 0) (𝓝 (sSup (q '' Iio 0))) := by
    simpa only [q, add_sub_cancel_left, mul_zero, sub_zero, id] using
      ((hsm.monotoneOn.mono fun _ h ↦ (mem_Iio.mp h).ne).tendsto_nhdsLT ⟨q 1, fun _ ⟨t, ht, e⟩ ↦
        e ▸ (hsm (mem_Iio.mp ht).ne one_ne_zero ((mem_Iio.mp ht).trans zero_lt_one)).le⟩).sub
        ((tendsto_const_nhds (x := γc)).mul (continuousWithinAt_id (x := 0)))
  rwa [hd.limUnder_eq]
/-- Right derivative limit `P'(0+)` exists for an admissible monopoly schedule (`K = 1`). -/
private theorem tendsto_deriv_right_zero_of_isAdmissible_one {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible 1 γc P) :
    Tendsto (deriv P) (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) (deriv P))) := by
  let q : ℝ → ℝ := fun n ↦ γc * n + deriv P n; have hsm := strictMonoOn_symMarginal_one hP
  have hd : Tendsto (deriv P) (𝓝[>] 0) (𝓝 (sInf (q '' Ioi 0))) := by
    simpa only [q, add_sub_cancel_left, mul_zero, sub_zero, id] using
      ((hsm.monotoneOn.mono fun _ h ↦ (mem_Ioi.mp h).ne').tendsto_nhdsGT ⟨q (-1),
        fun _ ⟨t, ht, e⟩ ↦ e ▸ (hsm (by norm_num) (mem_Ioi.mp ht).ne'
          (by linarith [mem_Ioi.mp ht])).le⟩).sub ((tendsto_const_nhds (x := γc)).mul
        (continuousWithinAt_id (x := 0)))
  rwa [hd.limUnder_eq]
private lemma tendsto_symMarginal_within {γc : ℝ} {P : ℝ → ℝ} {s : Set ℝ}
    (h : Tendsto (deriv P) (𝓝[s] 0) (𝓝 (limUnder (𝓝[s] 0) (deriv P)))) :
    Tendsto (fun n ↦ γc * n + deriv P n) (𝓝[s] 0) (𝓝 (limUnder (𝓝[s] 0) (deriv P))) := by
  simpa only [mul_zero, zero_add, id] using ((tendsto_const_nhds (x := γc)).mul
    (continuousWithinAt_id (s := s) (x := 0))).add h
/-- For an admissible monopoly schedule (`K = 1`), `P'(0-) ≤ P'(0+)`. -/
private theorem limUnder_deriv_left_le_right_of_isAdmissible_one {γc : ℝ} {P : ℝ → ℝ}
    (hP : IsAdmissible 1 γc P) :
    limUnder (𝓝[<] 0) (deriv P) ≤ limUnder (𝓝[>] 0) (deriv P) :=
  ge_of_tendsto (tendsto_symMarginal_within (tendsto_deriv_right_zero_of_isAdmissible_one hP))
    (eventually_nhdsWithin_of_forall fun _ hs ↦ le_of_tendsto (tendsto_symMarginal_within
      (tendsto_deriv_left_zero_of_isAdmissible_one hP)) (eventually_nhdsWithin_of_forall
      fun _ ht ↦ ((strictMonoOn_symMarginal_one hP) (mem_Iio.mp ht).ne (mem_Ioi.mp hs).ne'
        ((mem_Iio.mp ht).trans hs)).le))
/-- **Lemma A.2(1) (`\label{eq:lem:schedule:1:estimate}`)**: sharp & repaired `K = 1` bounds. -/
private theorem lem_schedule_1_estimate {γc : ℝ} {P : ℝ → ℝ} (hγc : 0 < γc)
    (hP : IsAdmissible 1 γc P) (y : ℝ) :
    let n := optTradeSym 1 γc P y
    let p0m := limUnder (𝓝[<] 0) (deriv P)
    let p0p := limUnder (𝓝[>] 0) (deriv P)
    (n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) - (γc / 2) * n ^ 2 ≤ P n) ∧
    (n * ((p0m + p0p) / 2) - (γc / 2) * n ^ 2 ≤ P n) ∧
    (-|((p0m + p0p) / 2)| * |n| - (γc / 2) * n ^ 2 ≤ P n) ∧
    (P n ≤ y ^ 2 / (2 * γc)) := by
  dsimp only; set n := optTradeSym 1 γc P y; set p0m := limUnder (𝓝[<] 0) (deriv P)
  set p0p := limUnder (𝓝[>] 0) (deriv P); have hPs := hP.isPriceSchedule
  let q : ℝ → ℝ := fun t ↦ γc * t + deriv P t; let Q : ℝ → ℝ := fun t ↦ (γc / 2) * t ^ 2 + P t
  have hQ0 : Q 0 = 0 := by simp [Q, hPs.map_zero]
  have hQ_cont : Continuous Q := (continuous_const.mul (continuous_pow 2)).add hPs.continuous
  have hsm := strictMonoOn_symMarginal_one hP
  have hup : P n ≤ y ^ 2 / (2 * γc) := by
    have h0 := hP.optTradeSym_isMaxOn_scalar (K := 1) le_rfl y (mem_univ 0)
    simp [hPs.map_zero] at h0; linarith [quad_upper_bound hγc n y]
  suffices h : n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) - (γc / 2) * n ^ 2 ≤ P n from
    ⟨h, by nlinarith [h, limUnder_deriv_left_le_right_of_isAdmissible_one hP, abs_nonneg n],
      by have ha := neg_le_abs (n * ((p0m + p0p) / 2)); rw [abs_mul, mul_comm |n|] at ha
         nlinarith [h, limUnder_deriv_left_le_right_of_isAdmissible_one hP, abs_nonneg n], hup⟩
  rcases lt_trichotomy n 0 with hn_neg | hn_zero | hn_pos
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope Q hn_neg hQ_cont.continuousOn fun _ ht ↦
      (@hasDerivAt_symQ γc P hPs _ ht.2.ne).differentiableAt.differentiableWithinAt
    have h1 : n * p0m ≤ Q n := (by rw [show q c = deriv Q c from
      (hasDerivAt_symQ hPs hc.2.ne).deriv.symm, hce, hQ0, zero_sub, zero_sub, neg_div_neg_eq,
      mul_div_cancel₀ _ hn_neg.ne] : Q n = n * q c) ▸ mul_le_mul_of_nonpos_left (ge_of_tendsto
      (tendsto_symMarginal_within (tendsto_deriv_left_zero_of_isAdmissible_one hP))
      (eventually_of_mem (Ioo_mem_nhdsLT hc.2) fun _ ht ↦ (hsm hc.2.ne ht.2.ne ht.1).le))
      hn_neg.le
    rw [abs_of_neg hn_neg]; dsimp [Q] at h1; linarith
  · rw [hn_zero, hPs.map_zero]; simp
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope Q hn_pos hQ_cont.continuousOn fun _ ht ↦
      (@hasDerivAt_symQ γc P hPs _ ht.1.ne').differentiableAt.differentiableWithinAt
    have h1 : n * p0p ≤ Q n := (by rw [show q c = deriv Q c from
      (hasDerivAt_symQ hPs hc.1.ne').deriv.symm, hce, hQ0, sub_zero, sub_zero,
      mul_div_cancel₀ _ hn_pos.ne'] : Q n = n * q c) ▸ mul_le_mul_of_nonneg_left (le_of_tendsto
      (tendsto_symMarginal_within (tendsto_deriv_right_zero_of_isAdmissible_one hP))
      (eventually_of_mem (Ioo_mem_nhdsGT hc.1) fun _ ht ↦ (hsm ht.1.ne' hc.1.ne' ht.2).le))
      hn_pos.le
    rw [abs_of_pos hn_pos]; dsimp [Q] at h1; linarith
end MonopolyEstimates


section SlopeLimitsAndMarginalInverse
/-- Generalized inverse `(P')⁻¹(m)` on `ℝ \ {0}` (`July26.tex:271`). -/
private noncomputable def marginalInv (P : ℝ → ℝ) (m : EReal) : EReal :=
  sInf ((fun n : ℝ ↦ (n : EReal)) '' {n : ℝ | n ≠ 0 ∧ m ≤ ((deriv P n : ℝ) : EReal)})
/-- Definitional unfolding lemma for `marginalInv`. -/
private theorem marginalInv_def (P : ℝ → ℝ) (m : EReal) : marginalInv P m =
    sInf ((fun n : ℝ ↦ (n : EReal)) '' {n : ℝ | n ≠ 0 ∧ m ≤ ((deriv P n : ℝ) : EReal)}) := by
  rfl
/-- `marginalInv P` is monotone nondecreasing on `EReal` for any `P : ℝ → ℝ`. -/
private theorem monotone_marginalInv (P : ℝ → ℝ) : Monotone (marginalInv P) := fun _ _ hm ↦
  sInf_le_sInf fun _ ⟨n, hn, h⟩ ↦ ⟨n, ⟨hn.1, hm.trans hn.2⟩, h⟩
private lemma exists_deriv_near {P : ℝ → ℝ} (hPs : IsPriceSchedule P) {n : ℝ} (hn : n ≠ 0)
    {s u : Set ℝ} [(𝓝[s] n).NeBot] (hu : u ∈ 𝓝 (deriv P n)) :
    ∃ x, deriv P x ∈ u ∧ x ∈ s ∧ x ≠ 0 :=
  ((((hPs.continuousOn_deriv.continuousAt (isOpen_compl_singleton.mem_nhds hn)
    ).tendsto.mono_left nhdsWithin_le_nhds).eventually hu).and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hn)))).exists

section
variable {K : ℕ} {γc : ℝ} {P : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P)
include hK hγc hP
/-- For admissible `P` (`2 ≤ K`, `0 < γc`), `deriv P` is strictly increasing on `ℝ \ {0}`. -/
private theorem deriv_strictMonoOn_of_isAdmissible : StrictMonoOn (deriv P) ({0}ᶜ) :=
  let c := ((isAdmissible_two_le_iff hK hγc).mp hP).2; fun _ x _ y h ↦
  (c.deriv_lt_slope (mem_univ _) (mem_univ _) h (hP.isPriceSchedule.differentiableAt x)).trans
    (c.slope_lt_deriv (mem_univ _) (mem_univ _) h (hP.isPriceSchedule.differentiableAt y))
private lemma dl0 : Tendsto (deriv P) (𝓝[<] 0) (𝓝 (limUnder (𝓝[<] 0) (deriv P))) :=
  tendsto_deriv_left_zero_of_isAdmissible_one (isAdmissible_one_of_isAdmissible hK hγc hP)
private lemma dr0 : Tendsto (deriv P) (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) (deriv P))) :=
  tendsto_deriv_right_zero_of_isAdmissible_one (isAdmissible_one_of_isAdmissible hK hγc hP)
/-- For admissible `P` (`2 ≤ K`, `0 < γc`) and `n ≠ 0`, `leftSlopeLim P < (deriv P n : EReal)`. -/
private theorem leftSlopeLim_lt_deriv {n : ℝ} (hn : n ≠ 0) :
    leftSlopeLim P < ((deriv P n : ℝ) : EReal) :=
  have h₀ : min (-1 : ℝ) (n - 1) < 0 := (min_le_left _ _).trans_lt (by norm_num)
  (by rw [leftSlopeLim_def]; exact sInf_le ⟨_, h₀, rfl⟩ : leftSlopeLim P ≤ _).trans_lt
    (EReal.coe_lt_coe_iff.mpr (deriv_strictMonoOn_of_isAdmissible hK hγc hP h₀.ne hn
      ((min_le_right _ _).trans_lt (sub_one_lt n))))
/-- For admissible `P` (`2 ≤ K`, `0 < γc`), `n ≠ 0 → (deriv P n : EReal) < rightSlopeLim P`. -/
private theorem deriv_lt_rightSlopeLim {n : ℝ} (hn : n ≠ 0) :
    ((deriv P n : ℝ) : EReal) < rightSlopeLim P :=
  have h₁ : 0 < max (1 : ℝ) (n + 1) := one_pos.trans_le (le_max_left _ _)
  (EReal.coe_lt_coe_iff.mpr (deriv_strictMonoOn_of_isAdmissible hK hγc hP hn h₁.ne'
    ((lt_add_one n).trans_le (le_max_right _ _)))).trans_le (by
      rw [rightSlopeLim_def]; exact le_sSup ⟨_, h₁, rfl⟩)
/-- `deriv P n → leftSlopeLim P` in `EReal` as `n → -∞`. -/
private theorem tendsto_deriv_atBot_leftSlopeLim :
    Tendsto (fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) atBot (𝓝 (leftSlopeLim P)) :=
  tendsto_order.2 ⟨fun _ h ↦ (eventually_lt_atBot 0).mono fun _ (hn : _ < 0) ↦ h.trans_le (by
      rw [leftSlopeLim_def]; exact sInf_le ⟨_, hn, rfl⟩), fun _ b ↦ by
    rw [gt_iff_lt, leftSlopeLim_def, sInf_lt_iff] at b; obtain ⟨_, ⟨n₀, h₀, rfl⟩, nb⟩ := b
    exact (eventually_le_atBot n₀).mono fun _ n ↦ (EReal.coe_le_coe_iff.mpr
      ((deriv_strictMonoOn_of_isAdmissible hK hγc hP).monotoneOn (n.trans_lt h₀).ne h₀.ne
        n)).trans_lt nb⟩
/-- `deriv P n → rightSlopeLim P` in `EReal` as `n → +∞`. -/
private theorem tendsto_deriv_atTop_rightSlopeLim :
    Tendsto (fun n : ℝ ↦ ((deriv P n : ℝ) : EReal)) atTop (𝓝 (rightSlopeLim P)) :=
  tendsto_order.2 ⟨fun _ a ↦ by
    rw [rightSlopeLim_def, lt_sSup_iff] at a; obtain ⟨_, ⟨n₀, h₀, rfl⟩, an⟩ := a
    exact (eventually_ge_atTop n₀).mono fun _ n ↦ an.trans_le (EReal.coe_le_coe_iff.mpr
      ((deriv_strictMonoOn_of_isAdmissible hK hγc hP).monotoneOn h₀.ne' (h₀.trans_le n).ne' n)),
    fun _ h ↦ (eventually_gt_atTop 0).mono fun _ (hn : 0 < _) ↦
      (by rw [rightSlopeLim_def]; exact le_sSup ⟨_, hn, rfl⟩ : _ ≤ rightSlopeLim P).trans_lt h⟩
private lemma deriv_lt_limUnder_left_zero {n : ℝ} (hn : n < 0) :
    deriv P n < limUnder (𝓝[<] 0) (deriv P) :=
  let h := deriv_strictMonoOn_of_isAdmissible hK hγc hP; have h2 : n / 2 < 0 := by linarith
  (h hn.ne h2.ne (by linarith)).trans_le (ge_of_tendsto (dl0 hK hγc hP)
    (eventually_of_mem (Ioo_mem_nhdsLT h2) fun _ t ↦ h.monotoneOn h2.ne t.2.ne t.1.le))
private lemma limUnder_right_zero_lt_deriv {n : ℝ} (hn : 0 < n) :
    limUnder (𝓝[>] 0) (deriv P) < deriv P n :=
  let h := deriv_strictMonoOn_of_isAdmissible hK hγc hP; have h2 : 0 < n / 2 := by linarith
  (le_of_tendsto (dr0 hK hγc hP) (eventually_of_mem (Ioo_mem_nhdsGT h2) fun _ t ↦
    h.monotoneOn t.1.ne' h2.ne' t.2.le)).trans_lt (h h2.ne' hn.ne' (by linarith))
/-- Strict lower bound `leftSlopeLim P < (P'(0-) : EReal)` for admissible `P` (`2 ≤ K`). -/
private theorem leftSlopeLim_lt_leftZeroDeriv :
    leftSlopeLim P < ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal) :=
  (leftSlopeLim_lt_deriv hK hγc hP (by norm_num : (-1 : ℝ) ≠ 0)).trans
    (EReal.coe_lt_coe_iff.mpr (deriv_lt_limUnder_left_zero hK hγc hP (by norm_num)))
/-- Non-strict lower bound `leftSlopeLim P ≤ (P'(0-) : EReal)`. -/
private theorem leftSlopeLim_le_leftZeroDeriv :
    leftSlopeLim P ≤ ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal) :=
  (leftSlopeLim_lt_leftZeroDeriv hK hγc hP).le
/-- Strict upper bound `(P'(0+) : EReal) < rightSlopeLim P` for admissible `P` (`2 ≤ K`). -/
private theorem rightZeroDeriv_lt_rightSlopeLim :
    ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal) < rightSlopeLim P :=
  (EReal.coe_lt_coe_iff.mpr (limUnder_right_zero_lt_deriv hK hγc hP one_pos)).trans
    (deriv_lt_rightSlopeLim hK hγc hP one_ne_zero)
/-- Non-strict upper bound `(P'(0+) : EReal) ≤ rightSlopeLim P`. -/
private theorem rightZeroDeriv_le_rightSlopeLim :
    ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal) ≤ rightSlopeLim P :=
  (rightZeroDeriv_lt_rightSlopeLim hK hγc hP).le
/-- Left-to-right zero derivative inequality `P'(0-) ≤ P'(0+)` for admissible `P` (`2 ≤ K`). -/
private theorem leftZeroDeriv_le_rightZeroDeriv :
    limUnder (𝓝[<] 0) (deriv P) ≤ limUnder (𝓝[>] 0) (deriv P) :=
  limUnder_deriv_left_le_right_of_isAdmissible_one (isAdmissible_one_of_isAdmissible hK hγc hP)
/-- `marginalInv P m = ⊥` whenever `m ≤ leftSlopeLim P`. -/
private theorem marginalInv_of_le_leftSlopeLim {m : EReal} (hm : m ≤ leftSlopeLim P) :
    marginalInv P m = ⊥ := (EReal.eq_bot_iff_forall_lt _).mpr fun y ↦
  have hn : min (-1 : ℝ) (y - 1) < 0 := (min_le_left _ _).trans_lt (by norm_num)
  (show marginalInv P m ≤ ((min (-1 : ℝ) (y - 1) : ℝ) : EReal) from marginalInv_def P m ▸
    sInf_le ⟨_, ⟨hn.ne, hm.trans (leftSlopeLim_lt_deriv hK hγc hP hn.ne).le⟩, rfl⟩).trans_lt
    (EReal.coe_lt_coe_iff.mpr ((min_le_right _ _).trans_lt (sub_one_lt y)))
/-- `marginalInv P m = ⊤` whenever `rightSlopeLim P ≤ m`. -/
private theorem marginalInv_of_rightSlopeLim_le {m : EReal} (hm : rightSlopeLim P ≤ m) :
    marginalInv P m = ⊤ := by
  have he : {n : ℝ | n ≠ 0 ∧ m ≤ ((deriv P n : ℝ) : EReal)} = ∅ := eq_empty_of_forall_notMem
    fun _ ⟨hn, h⟩ ↦ (deriv_lt_rightSlopeLim hK hγc hP hn).not_ge (hm.trans h)
  rw [marginalInv_def, he, image_empty, sInf_empty]
/-- `marginalInv P m = 0` whenever `m` lies in `[P'(0-), P'(0+)]`. -/
private theorem marginalInv_of_mem_Icc_zeroDeriv {m : EReal}
    (hmL : ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal) ≤ m)
    (hmR : m ≤ ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal)) : marginalInv P m = 0 := by
  rw [marginalInv_def]
  refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (le_sInf fun _ ⟨_, ⟨hx, h⟩, e⟩ ↦
    e ▸ EReal.coe_nonneg.mpr ((lt_or_gt_of_ne hx).resolve_left fun h0 ↦
      (deriv_lt_limUnder_left_zero hK hγc hP h0).not_ge
        (EReal.coe_le_coe_iff.mp (hmL.trans h))).le)
  obtain ⟨ε, hε0, hε⟩ := EReal.exists_between_coe_real hlt
  exact hε.not_ge (sInf_le ⟨ε, ⟨(EReal.coe_pos.mp hε0).ne', hmR.trans (EReal.coe_le_coe_iff.mpr
    (limUnder_right_zero_lt_deriv hK hγc hP (EReal.coe_pos.mp hε0)).le)⟩, rfl⟩)
/-- `(marginalInv P m).toReal = 0` when `m ∈ [P'(0-), P'(0+)]`. -/
private theorem toReal_marginalInv_eq_zero_of_mem_Icc {m : ℝ}
    (hm : m ∈ Set.Icc (limUnder (𝓝[<] 0) (deriv P)) (limUnder (𝓝[>] 0) (deriv P))) :
    (marginalInv P (m : EReal)).toReal = 0 := by
  rw [marginalInv_of_mem_Icc_zeroDeriv hK hγc hP (EReal.coe_le_coe_iff.mpr hm.1)
    (EReal.coe_le_coe_iff.mpr hm.2), EReal.toReal_zero]
/-- At any nonzero point `n ≠ 0`, `marginalInv P (deriv P n : EReal) = (n : EReal)`. -/
private theorem marginalInv_deriv {n : ℝ} (hn : n ≠ 0) :
    marginalInv P ((deriv P n : ℝ) : EReal) = (n : EReal) :=
  marginalInv_def P _ ▸ le_antisymm (sInf_le ⟨n, ⟨hn, le_rfl⟩, rfl⟩)
    (le_sInf fun _ ⟨_, ⟨hx, h⟩, e⟩ ↦ e ▸ EReal.coe_le_coe_iff.mpr (not_lt.mp fun hlt ↦
      (deriv_strictMonoOn_of_isAdmissible hK hγc hP hx hn hlt).not_ge
        (EReal.coe_le_coe_iff.mp h)))
/-- If `m ∈ (leftSlopeLim P, P'(0-))`, there exists `n < 0` with `(deriv P n : EReal) = m`. -/
private theorem exists_neg_deriv_eq_of_mem_Ioo {m : EReal} (hmL : leftSlopeLim P < m)
    (hmR : m < ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal)) :
    ∃ n < 0, ((deriv P n : ℝ) : EReal) = m := by
  have hr := EReal.coe_toReal (hmR.trans (EReal.coe_lt_top _)).ne (bot_le.trans_lt hmL).ne'
  obtain ⟨n₂, h2g, h20⟩ := (((dl0 hK hγc hP).eventually (Ioi_mem_nhds
    (EReal.coe_lt_coe_iff.mp (hr.symm ▸ hmR)))).and eventually_mem_nhdsWithin).exists
  obtain ⟨n₁, h1l, h12⟩ := (((tendsto_deriv_atBot_leftSlopeLim hK hγc hP).eventually
    (Iio_mem_nhds hmL)).and (eventually_le_atBot n₂)).exists
  obtain ⟨n, hm, hd⟩ := intermediate_value_Icc h12
    (hP.isPriceSchedule.continuousOn_deriv.mono fun _ hx ↦ (hx.2.trans_lt h20).ne)
    ⟨EReal.coe_le_coe_iff.mp (hr.symm ▸ h1l.le), h2g.le⟩
  exact ⟨n, hm.2.trans_lt h20, by rw [← hr, hd]⟩
/-- If `m ∈ (P'(0+), rightSlopeLim P)`, there exists `n > 0` with `(deriv P n : EReal) = m`. -/
private theorem exists_pos_deriv_eq_of_mem_Ioo {m : EReal}
    (hmL : ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal) < m) (hmR : m < rightSlopeLim P) :
    ∃ n > 0, ((deriv P n : ℝ) : EReal) = m := by
  have hr := EReal.coe_toReal (hmR.trans_le le_top).ne ((EReal.bot_lt_coe _).trans hmL).ne'
  obtain ⟨n₁, h1l, h10⟩ := (((dr0 hK hγc hP).eventually (Iio_mem_nhds
    (EReal.coe_lt_coe_iff.mp (hr.symm ▸ hmL)))).and eventually_mem_nhdsWithin).exists
  obtain ⟨n₂, h2g, h12⟩ := (((tendsto_deriv_atTop_rightSlopeLim hK hγc hP).eventually
    (Ioi_mem_nhds hmR)).and (eventually_ge_atTop n₁)).exists
  obtain ⟨n, hm, hd⟩ := intermediate_value_Icc h12
    (hP.isPriceSchedule.continuousOn_deriv.mono fun _ hx ↦ (h10.trans_le hx.1).ne')
    ⟨h1l.le, EReal.coe_le_coe_iff.mp (hr.symm ▸ h2g.le)⟩
  exact ⟨n, h10.trans_le hm.1, by rw [← hr, hd]⟩
/-- For `leftSlopeLim P < m`, `marginalInv P m ≠ ⊥`. -/
private theorem marginalInv_ne_bot_of_mem_Ioo {m : EReal} (hmL : leftSlopeLim P < m) :
    marginalInv P m ≠ ⊥ := (lt_or_ge m ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal)).elim
  (fun h ↦ let ⟨n, hn, hd⟩ := exists_neg_deriv_eq_of_mem_Ioo hK hγc hP hmL h
    hd ▸ marginalInv_deriv hK hγc hP hn.ne ▸ EReal.coe_ne_bot n)
  fun h ↦ ((by simp : (⊥ : EReal) < 0).trans_le ((marginalInv_of_mem_Icc_zeroDeriv hK hγc hP
    le_rfl (EReal.coe_le_coe_iff.mpr (leftZeroDeriv_le_rightZeroDeriv hK hγc hP))) ▸
    monotone_marginalInv P h)).ne'
/-- For `m < rightSlopeLim P`, `marginalInv P m ≠ ⊤`. -/
private theorem marginalInv_ne_top_of_mem_Ioo {m : EReal} (hmR : m < rightSlopeLim P) :
    marginalInv P m ≠ ⊤ := (le_or_gt m ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal)).elim
  (fun h ↦ ((monotone_marginalInv P h).trans_lt ((marginalInv_of_mem_Icc_zeroDeriv hK hγc hP
    (EReal.coe_le_coe_iff.mpr (leftZeroDeriv_le_rightZeroDeriv hK hγc hP)) le_rfl).symm ▸
    EReal.zero_lt_top)).ne)
  fun h ↦ let ⟨n, hn, hd⟩ := exists_pos_deriv_eq_of_mem_Ioo hK hγc hP h hmR
    hd ▸ marginalInv_deriv hK hγc hP hn.ne' ▸ EReal.coe_ne_top n
private lemma marginalInv_eq_coe_of_not_Icc {m : EReal}
    (hm : m ∈ Ioo (leftSlopeLim P) (rightSlopeLim P)) (hnm : m ∉ Icc ((limUnder (𝓝[<] 0)
      (deriv P) : ℝ) : EReal) ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal)) :
    ∃ n : ℝ, n ≠ 0 ∧ ((deriv P n : ℝ) : EReal) = m ∧ marginalInv P m = (n : EReal) := by
  rcases not_and_or.mp hnm with h | h
  · obtain ⟨n, hn, hd⟩ := exists_neg_deriv_eq_of_mem_Ioo hK hγc hP hm.1 (not_le.mp h)
    exact ⟨n, hn.ne, hd, hd ▸ marginalInv_deriv hK hγc hP hn.ne⟩
  · obtain ⟨n, hn, hd⟩ := exists_pos_deriv_eq_of_mem_Ioo hK hγc hP (not_le.mp h) hm.2
    exact ⟨n, hn.ne', hd, hd ▸ marginalInv_deriv hK hγc hP hn.ne'⟩
private lemma deriv_toReal_marginalInv_of_ne_zero {m : ℝ} (hmL : leftSlopeLim P < (m : EReal))
    (hmR : (m : EReal) < rightSlopeLim P) (hn : (marginalInv P (m : EReal)).toReal ≠ 0) :
    deriv P (marginalInv P (m : EReal)).toReal = m :=
  let ⟨_, _, hdx, hmx⟩ := marginalInv_eq_coe_of_not_Icc hK hγc hP ⟨hmL, hmR⟩ fun hm ↦
    hn (by rw [marginalInv_of_mem_Icc_zeroDeriv hK hγc hP hm.1 hm.2, EReal.toReal_zero])
  EReal.coe_eq_coe_iff.mp (hmx ▸ EReal.toReal_coe _ ▸ hdx)
/-- Strict monotonicity of `marginalInv P` off `[P'(0-), P'(0+)]`. -/
private theorem strictMonoOn_marginalInv_of_strict :
    StrictMonoOn (marginalInv P) (Set.Ioo (leftSlopeLim P) (rightSlopeLim P) \
      Set.Icc ((limUnder (𝓝[<] 0) (deriv P) : ℝ) : EReal)
        ((limUnder (𝓝[>] 0) (deriv P) : ℝ) : EReal)) := fun _ h₁ _ h₂ hlt ↦
  let ⟨_, hn₁, hd₁, hr₁⟩ := marginalInv_eq_coe_of_not_Icc hK hγc hP h₁.1 h₁.2
  let ⟨_, hn₂, hd₂, hr₂⟩ := marginalInv_eq_coe_of_not_Icc hK hγc hP h₂.1 h₂.2
  hr₁ ▸ hr₂ ▸ EReal.coe_lt_coe_iff.mpr (not_le.mp fun hle ↦ hlt.not_ge (hd₁ ▸ hd₂ ▸
    EReal.coe_le_coe_iff.mpr ((deriv_strictMonoOn_of_isAdmissible hK hγc hP).monotoneOn
      hn₂ hn₁ hle)))
/-- `(marginalInv P (m : EReal)).toReal` is continuous on `(leftSlopeLim P, rightSlopeLim P)`. -/
private theorem continuousOn_toReal_marginalInv :
    ContinuousOn (fun m : ℝ ↦ (marginalInv P (m : EReal)).toReal)
      {m : ℝ | leftSlopeLim P < (m : EReal) ∧ (m : EReal) < rightSlopeLim P} := fun _ hm ↦
  let s := {m : ℝ | leftSlopeLim P < (m : EReal) ∧ (m : EReal) < rightSlopeLim P}
  have himg : (fun m : ℝ ↦ (marginalInv P (m : EReal)).toReal) '' s = univ :=
    eq_univ_iff_forall.mpr fun n ↦ (eq_or_ne n 0).elim (fun h0 ↦ ⟨limUnder (𝓝[<] 0) (deriv P),
      ⟨leftSlopeLim_lt_leftZeroDeriv hK hγc hP, (EReal.coe_le_coe_iff.mpr
        (leftZeroDeriv_le_rightZeroDeriv hK hγc hP)).trans_lt
        (rightZeroDeriv_lt_rightSlopeLim hK hγc hP)⟩, h0.symm ▸
        toReal_marginalInv_eq_zero_of_mem_Icc hK hγc hP
          ⟨le_rfl, leftZeroDeriv_le_rightZeroDeriv hK hγc hP⟩⟩)
      fun hn ↦ ⟨deriv P n, ⟨leftSlopeLim_lt_deriv hK hγc hP hn,
        deriv_lt_rightSlopeLim hK hγc hP hn⟩,
        (congrArg EReal.toReal (marginalInv_deriv hK hγc hP hn)).trans (EReal.toReal_coe n)⟩
  (continuousAt_of_monotoneOn_of_image_mem_nhds (s := s) (fun _ h₁ _ h₂ h ↦
      EReal.toReal_le_toReal (monotone_marginalInv P (EReal.coe_le_coe_iff.mpr h))
        (marginalInv_ne_bot_of_mem_Ioo hK hγc hP h₁.1)
        (marginalInv_ne_top_of_mem_Ioo hK hγc hP h₂.2))
    ((isOpen_Ioo.preimage continuous_coe_real_ereal).mem_nhds hm)
    (himg ▸ univ_mem)).continuousWithinAt
/-- `marginalInv P` is continuous on `Set.Ioo (leftSlopeLim P) (rightSlopeLim P)`. -/
private theorem continuousOn_marginalInv :
    ContinuousOn (marginalInv P) (Set.Ioo (leftSlopeLim P) (rightSlopeLim P)) :=
  ((continuous_coe_real_ereal.continuousOn.comp (continuousOn_toReal_marginalInv hK hγc hP)
    fun _ _ ↦ mem_univ _).comp (EReal.continuousOn_toReal.mono fun _ hm h ↦ h.elim (fun e ↦
      (e ▸ hm.1).not_ge bot_le) fun e ↦ (e ▸ hm.2).not_ge le_top) fun _ hm ↦ by dsimp; rwa
      [EReal.coe_toReal (hm.2.trans_le le_top).ne (bot_le.trans_lt hm.1).ne']).congr fun _ hm ↦
    by dsimp only [Function.comp_apply]; rw [EReal.coe_toReal (hm.2.trans_le le_top).ne
      (bot_le.trans_lt hm.1).ne', EReal.coe_toReal (marginalInv_ne_top_of_mem_Ioo hK hγc hP hm.2)
      (marginalInv_ne_bot_of_mem_Ioo hK hγc hP hm.1)]
private lemma marginalInv_lt_iff_lt_deriv {ℓ n : ℝ} (hn : n ≠ 0) :
    marginalInv P (ℓ : EReal) < (n : EReal) ↔ (ℓ : EReal) < ((deriv P n : ℝ) : EReal) :=
  ⟨fun h ↦ EReal.coe_lt_coe_iff.mpr (not_le.mp fun e ↦ h.not_ge ((marginalInv_deriv hK hγc hP
    hn).symm.trans_le (monotone_marginalInv P (EReal.coe_le_coe_iff.mpr e)))), fun hlt ↦ by
    obtain ⟨x, hxd, hxn, hx0⟩ := exists_deriv_near hP.isPriceSchedule hn (s := Iio n)
      (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mp hlt))
    exact (by rw [marginalInv_def]; exact sInf_le ⟨x, ⟨hx0, EReal.coe_le_coe_iff.mpr hxd.le⟩,
      rfl⟩ : marginalInv P (ℓ : EReal) ≤ (x : EReal)).trans_lt (EReal.coe_lt_coe_iff.mpr hxn)⟩
private lemma lt_marginalInv_iff_deriv_lt {r n : ℝ} (hn : n ≠ 0) :
    (n : EReal) < marginalInv P (r : EReal) ↔ ((deriv P n : ℝ) : EReal) < (r : EReal) :=
  ⟨fun h ↦ EReal.coe_lt_coe_iff.mpr (not_le.mp fun e ↦ h.not_ge ((monotone_marginalInv P
    (EReal.coe_le_coe_iff.mpr e)).trans_eq (marginalInv_deriv hK hγc hP hn))), fun hlt ↦ by
    obtain ⟨x, hxd, hnx, hx0⟩ := exists_deriv_near hP.isPriceSchedule hn (s := Ioi n)
      (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hlt))
    rw [marginalInv_def]; refine (EReal.coe_lt_coe_iff.mpr hnx).trans_le (le_sInf ?_)
    rintro _ ⟨z, ⟨hz, hzr⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (not_lt.mp fun hzx ↦ (hxd.trans_le (EReal.coe_le_coe_iff.mp
      hzr)).not_ge ((deriv_strictMonoOn_of_isAdmissible hK hγc hP).monotoneOn hz hx0 hzx.le))⟩
private lemma convex_deriv_mul_sub_le {x n : ℝ} (hx : x ≠ 0) :
    deriv P x * (n - x) ≤ P n - P x ∧ (n ≠ x → deriv P x * (n - x) < P n - P x) :=
  have hPs := hP.isPriceSchedule; have hc := ((isAdmissible_two_le_iff hK hγc).mp hP).2
  have hlt (hne : n ≠ x) : deriv P x * (n - x) < P n - P x := (lt_or_gt_of_ne hne).elim
    (fun h ↦ by linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp (slope_def_field P n x ▸
      hc.slope_lt_deriv (mem_univ n) (mem_univ x) h (hPs.differentiableAt hx))])
    fun h ↦ (lt_div_iff₀ (sub_pos.mpr h)).mp (slope_def_field P x n ▸
      hc.deriv_lt_slope (mem_univ x) (mem_univ n) h (hPs.differentiableAt hx))
  ⟨(eq_or_ne n x).elim (fun e ↦ by simp [e]) fun h ↦ (hlt h).le, hlt⟩
private lemma convex_zero_mul_le {m n : ℝ} (hL : limUnder (𝓝[<] 0) (deriv P) ≤ m)
    (hR : m ≤ limUnder (𝓝[>] 0) (deriv P)) : m * n ≤ P n - P 0 ∧ (n ≠ 0 → m * n < P n - P 0) :=
  have hPs := hP.isPriceSchedule
  have hlt (hn : n ≠ 0) : m * n < P n - P 0 := by
    rcases lt_or_gt_of_ne hn with h | h
    · obtain ⟨_, hc, he⟩ := exists_deriv_eq_slope P h hPs.continuous.continuousOn
        fun _ z ↦ (hPs.differentiableAt z.2.ne).differentiableWithinAt
      linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp (he ▸ deriv_lt_limUnder_left_zero hK hγc hP
        hc.2), mul_le_mul_of_nonpos_right hL h.le]
    · obtain ⟨_, hc, he⟩ := exists_deriv_eq_slope P h hPs.continuous.continuousOn
        fun _ z ↦ (hPs.differentiableAt z.1.ne').differentiableWithinAt
      linarith [(lt_div_iff₀ (sub_pos.mpr h)).mp (he ▸ limUnder_right_zero_lt_deriv hK hγc hP
        hc.1), mul_le_mul_of_nonneg_right hR h.le]
  ⟨(eq_or_ne n 0).elim (fun e ↦ by simp [e]) fun h ↦ (hlt h).le, hlt⟩
end
end SlopeLimitsAndMarginalInverse

section HeterogeneousClientTheorem28
/-- Compatibility lower threshold `\ol \ell = \max_k \ell_k` (`\label{eq:ol:lr}`). -/
private noncomputable def compatLeftLim {K : ℕ} (P : Fin K → ℝ → ℝ) : EReal := ⨆ k, leftSlopeLim (P k)
/-- Definitional unfolding lemma for `compatLeftLim`. -/
private theorem compatLeftLim_def {K : ℕ} (P : Fin K → ℝ → ℝ) :
    compatLeftLim P = ⨆ k : Fin K, leftSlopeLim (P k) := by rfl
/-- Compatibility upper threshold `\ol r = \min_k r_k` (`\label{eq:ol:lr}`). -/
private noncomputable def compatRightLim {K : ℕ} (P : Fin K → ℝ → ℝ) : EReal := ⨅ k, rightSlopeLim (P k)
/-- Definitional unfolding lemma for `compatRightLim`. -/
private theorem compatRightLim_def {K : ℕ} (P : Fin K → ℝ → ℝ) :
    compatRightLim P = ⨅ k : Fin K, rightSlopeLim (P k) := by rfl
private lemma leftSlopeLim_le_compat {K : ℕ} (P : Fin K → ℝ → ℝ) (k : Fin K) :
    leftSlopeLim (P k) ≤ compatLeftLim P := compatLeftLim_def P ▸ le_iSup (leftSlopeLim ∘ P) k
private lemma compat_le_rightSlopeLim {K : ℕ} (P : Fin K → ℝ → ℝ) (k : Fin K) :
    compatRightLim P ≤ rightSlopeLim (P k) := compatRightLim_def P ▸ iInf_le (rightSlopeLim ∘ P) k
private lemma exists_argmax_compatLeftLim {K : ℕ} (hK : 1 ≤ K) (P : Fin K → ℝ → ℝ) :
    ∃ k₁ : Fin K, compatLeftLim P = leftSlopeLim (P k₁) :=
  let ⟨k₁, _, hk₁⟩ := Finset.exists_max_image Finset.univ (leftSlopeLim ∘ P) ⟨⟨0, hK⟩, by simp⟩
  ⟨k₁, le_antisymm (iSup_le fun k ↦ hk₁ k (Finset.mem_univ k)) (leftSlopeLim_le_compat P k₁)⟩
private lemma exists_argmin_compatRightLim {K : ℕ} (hK : 1 ≤ K) (P : Fin K → ℝ → ℝ) :
    ∃ k₂ : Fin K, compatRightLim P = rightSlopeLim (P k₂) :=
  let ⟨k₂, _, hk₂⟩ := Finset.exists_min_image Finset.univ (rightSlopeLim ∘ P) ⟨⟨0, hK⟩, by simp⟩
  ⟨k₂, le_antisymm (compat_le_rightSlopeLim P k₂) (le_iInf fun k ↦ hk₂ k (Finset.mem_univ k))⟩
private lemma continuousOn_sum_fin {K : ℕ} {f : Fin K → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ k, ContinuousOn (f k) s) : ContinuousOn (fun m ↦ ∑ k, f k m) s :=
  Finset.induction (by simpa using continuousOn_const)
    (fun a _ ha ih ↦ by simpa [Finset.sum_insert ha] using (hf a).fun_add ih) Finset.univ
private noncomputable def hetYield (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (m : ℝ) : ℝ :=
  m + γc * ∑ k : Fin K, (marginalInv (P k) (m : EReal)).toReal
private noncomputable def hetMarginal (K : ℕ) (γc : ℝ) (P : Fin K → ℝ → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ m : ℝ, compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P ∧
      hetYield K γc P m = y then Classical.choose h else 0
private lemma sum_update_apply {K : ℕ} (P : Fin K → ℝ → ℝ) (f : Fin K → ℝ) (k : Fin K) (a : ℝ) :
    ∑ j : Fin K, P j (Function.update f k a j) = ∑ j : Fin K, P j (f j) - P k (f k) + P k a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ (fun j ↦
    P j (f j)) (Finset.mem_univ k), Function.update_self, Finset.sum_congr rfl fun j hj ↦
    by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]; ring

section
variable {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
  (hP : ∀ k : Fin K, IsAdmissible K γc (P k))
include hK hγc hP
private lemma toReal_marginalInv_mono_of_compat (k : Fin K) {a b : ℝ} (hab : a ≤ b)
    (haL : compatLeftLim P < (a : EReal)) (hbR : (b : EReal) < compatRightLim P) :
    (marginalInv (P k) (a : EReal)).toReal ≤ (marginalInv (P k) (b : EReal)).toReal :=
  EReal.toReal_le_toReal (monotone_marginalInv (P k) (EReal.coe_le_coe_iff.mpr hab))
    (marginalInv_ne_bot_of_mem_Ioo hK hγc (hP k) ((leftSlopeLim_le_compat P k).trans_lt haL))
    (marginalInv_ne_top_of_mem_Ioo hK hγc (hP k) (hbR.trans_le (compat_le_rightSlopeLim P k)))
private lemma hetYield_strictMonoOn : StrictMonoOn (hetYield K γc P)
    {m : ℝ | compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P} := fun _ h₁ _ h₂ h ↦
  by dsimp [hetYield]; linarith [mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
    fun k _ ↦ toReal_marginalInv_mono_of_compat hK hγc hP k h.le h₁.1 h₂.2) hγc.le]
private lemma hetYield_surj (hlim : compatLeftLim P < compatRightLim P) (y : ℝ) :
    ∃ m : ℝ, compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P ∧
      hetYield K γc P m = y := by
  obtain ⟨m₀, hm₀L, hm₀R⟩ := EReal.exists_between_coe_real hlim
  obtain ⟨k₁, hk₁⟩ := exists_argmax_compatLeftLim (by omega : 1 ≤ K) P
  obtain ⟨k₂, hk₂⟩ := exists_argmin_compatRightLim (by omega : 1 ≤ K) P
  let M k := ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m₀ : EReal)).toReal
  obtain ⟨n₁, hd₁, hn₁, hb₁⟩ := (((tendsto_deriv_atBot_leftSlopeLim hK hγc (hP k₁)).eventually
    (Iio_mem_nhds (hk₁ ▸ hm₀L))).and ((eventually_lt_atBot (0 : ℝ)).and
      (eventually_le_atBot ((y - m₀ - γc * M k₁) / γc)))).exists
  obtain ⟨n₂, hd₂, hn₂, hb₂⟩ := (((tendsto_deriv_atTop_rightSlopeLim hK hγc (hP k₂)).eventually
    (Ioi_mem_nhds (hk₂ ▸ hm₀R))).and ((eventually_gt_atTop (0 : ℝ)).and
      (eventually_ge_atTop ((y - m₀ - γc * M k₂) / γc)))).exists
  have hm₁ := hk₁ ▸ leftSlopeLim_lt_deriv hK hγc (hP k₁) hn₁.ne
  have hm₂ := hk₂ ▸ deriv_lt_rightSlopeLim hK hγc (hP k₂) hn₂.ne'
  have hle₁ := EReal.coe_le_coe_iff.mp hd₁.le; have hge₂ := EReal.coe_le_coe_iff.mp hd₂.le
  let s := {m : ℝ | compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P}
  have hsub : Icc (deriv (P k₁) n₁) (deriv (P k₂) n₂) ⊆ s := fun _ ⟨h1, h2⟩ ↦
    ⟨hm₁.trans_le (EReal.coe_le_coe_iff.mpr h1), (EReal.coe_le_coe_iff.mpr h2).trans_lt hm₂⟩
  have hL : hetYield K γc P (deriv (P k₁) n₁) ≤ y := by
    dsimp [hetYield]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
      marginalInv_deriv hK hγc (hP k₁) hn₁.ne, EReal.toReal_coe]
    nlinarith [(le_div_iff₀ hγc).mp hb₁, Finset.sum_le_sum (s := Finset.univ.erase k₁) fun j _ ↦
      toReal_marginalInv_mono_of_compat hK hγc hP j hle₁ hm₁ hm₀R]
  have hR : y ≤ hetYield K γc P (deriv (P k₂) n₂) := by
    dsimp [hetYield]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₂),
      marginalInv_deriv hK hγc (hP k₂) hn₂.ne', EReal.toReal_coe]
    nlinarith [(div_le_iff₀ hγc).mp hb₂, Finset.sum_le_sum (s := Finset.univ.erase k₂) fun j _ ↦
      toReal_marginalInv_mono_of_compat hK hγc hP j hge₂ hm₀L hm₂]
  have hcont : ContinuousOn (hetYield K γc P) s := continuousOn_id.add (continuousOn_const.mul
    (continuousOn_sum_fin fun k ↦ (continuousOn_toReal_marginalInv hK hγc (hP k)).mono
      fun _ ⟨h1, h2⟩ ↦ ⟨(leftSlopeLim_le_compat P k).trans_lt h1,
        h2.trans_le (compat_le_rightSlopeLim P k)⟩))
  let ⟨m, hm, hm_eq⟩ := intermediate_value_Icc (hle₁.trans hge₂) (hcont.mono hsub) ⟨hL, hR⟩
  exact ⟨m, (hsub hm).1, (hsub hm).2, hm_eq⟩
private lemma hetMarginal_spec (hlim : compatLeftLim P < compatRightLim P) (y : ℝ) :
    compatLeftLim P < (hetMarginal K γc P y : EReal) ∧ (hetMarginal K γc P y : EReal) <
      compatRightLim P ∧ hetYield K γc P (hetMarginal K γc P y) = y := by
  classical
  have hex := hetYield_surj hK hγc hP hlim y
  simpa [hetMarginal, dif_pos hex] using Classical.choose_spec hex
private lemma hetMarginal_eq_of_mem (hlim : compatLeftLim P < compatRightLim P) {m y : ℝ}
    (hmL : compatLeftLim P < (m : EReal)) (hmR : (m : EReal) < compatRightLim P)
    (hy : hetYield K γc P m = y) : hetMarginal K γc P y = m :=
  let h := hetMarginal_spec hK hγc hP hlim y
  (hetYield_strictMonoOn hK hγc hP).injOn ⟨h.1, h.2.1⟩ ⟨hmL, hmR⟩ (h.2.2.trans hy.symm)
private lemma hetMarginal_strictMono (hlim : compatLeftLim P < compatRightLim P) :
    StrictMono (hetMarginal K γc P) := fun y₁ y₂ _ ↦ by
  have h1 := hetMarginal_spec hK hγc hP hlim y₁; have h2 := hetMarginal_spec hK hγc hP hlim y₂
  by_contra! hle; linarith [(hetYield_strictMonoOn hK hγc hP).monotoneOn
    ⟨h2.1, h2.2.1⟩ ⟨h1.1, h1.2.1⟩ hle, h1.2.2, h2.2.2]
private lemma hetMarginal_isMaxOn_and_unique (hlim : compatLeftLim P < compatRightLim P) (y : ℝ) :
    let n_opt : Fin K → ℝ := fun k ↦ (marginalInv (P k) (hetMarginal K γc P y : EReal)).toReal
    IsMaxOn (clientPayoff K γc P y) univ n_opt ∧
      ∀ n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) univ n → n = n_opt := by
  intro n_opt; have hsp := hetMarginal_spec hK hγc hP hlim y; let m := hetMarginal K γc P y
  have hterm (n : Fin K → ℝ) (k : Fin K) : m * (n k - n_opt k) ≤ P k (n k) - P k (n_opt k) ∧
      (n k ≠ n_opt k → m * (n k - n_opt k) < P k (n k) - P k (n_opt k)) := by
    have hmL := (leftSlopeLim_le_compat P k).trans_lt hsp.1
    have hmR := hsp.2.1.trans_le (compat_le_rightSlopeLim P k)
    rcases eq_or_ne (n_opt k) 0 with hk0 | hkne
    · have hmIcc : (m : EReal) ∈ Icc ((limUnder (𝓝[<] 0) (deriv (P k)) : ℝ) : EReal)
          ((limUnder (𝓝[>] 0) (deriv (P k)) : ℝ) : EReal) := by_contra fun hnm ↦
        let ⟨_, hx, _, hmx⟩ := marginalInv_eq_coe_of_not_Icc hK hγc (hP k) ⟨hmL, hmR⟩ hnm
        hx (hk0 ▸ by dsimp [n_opt, m]; rw [hmx, EReal.toReal_coe])
      simpa [hk0] using convex_zero_mul_le hK hγc (hP k) (n := n k)
        (EReal.coe_le_coe_iff.mp hmIcc.1) (EReal.coe_le_coe_iff.mp hmIcc.2)
    · have hd : deriv (P k) (n_opt k) = m :=
        deriv_toReal_marginalInv_of_ne_zero hK hγc (hP k) hmL hmR hkne
      exact hd ▸ convex_deriv_mul_sub_le hK hγc (hP k) hkne (n := n k)
  have hdiff (n : Fin K → ℝ) : clientPayoff K γc P y n_opt - clientPayoff K γc P y n =
      (∑ k, (P k (n k) - P k (n_opt k) - m * (n k - n_opt k))) +
        (γc / 2) * (∑ k, n k - ∑ k, n_opt k) ^ 2 := by
    have hy_eq : y = m + γc * ∑ k, n_opt k := hsp.2.2.symm
    simp only [clientPayoff_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_eq]; ring
  refine ⟨fun n _ ↦ sub_nonneg.mp (hdiff n ▸ add_nonneg (Finset.sum_nonneg fun k _ ↦
      sub_nonneg.mpr (hterm n k).1) (by positivity)), fun n hn ↦ by_contra fun hne ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  exact (hdiff n ▸ add_pos_of_pos_of_nonneg ((sub_pos.mpr ((hterm n k₀).2 hk₀)).trans_le
    (Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (hterm n k).1) (Finset.mem_univ k₀)))
    (by positivity)).not_ge (sub_nonpos.mpr (hn (mem_univ n_opt)))
/-- **Theorem 2.8 (`\label{thm:schedules het}`)**: compatibility via limiting slopes. -/
private theorem areCompatible_iff_slopeLims :
    AreCompatible K γc P ↔ compatLeftLim P < compatRightLim P := by
  refine ⟨fun hcomp ↦ ?_, fun hlim ↦ areCompatible_iff.mpr
    ⟨hP, 0, _, (hetMarginal_isMaxOn_and_unique hK hγc hP hlim 0).1⟩⟩
  obtain ⟨_, ybar, nbar, hnbar⟩ := areCompatible_iff.mp hcomp
  let m := ybar - γc * ∑ j : Fin K, nbar j
  have hmem (k : Fin K) :
      leftSlopeLim (P k) < (m : EReal) ∧ (m : EReal) < rightSlopeLim (P k) := by
    have hineq (t : ℝ) : m * t - (γc / 2) * t ^ 2 ≤ P k (nbar k + t) - P k (nbar k) := by
      have hn' := hnbar (mem_univ (Function.update nbar k (nbar k + t)))
      simp only [clientPayoff_apply, sum_update_apply (fun _ x ↦ x), sum_update_apply P,
        Set.mem_ofPred_eq] at hn'; dsimp [m]; nlinarith
    have hPs := (hP k).isPriceSchedule; have hc := ((isAdmissible_two_le_iff hK hγc).mp (hP k)).2
    rcases eq_or_ne (nbar k) 0 with hk0 | hk0
    · rw [hk0] at hineq; simp only [zero_add] at hineq
      have hmt (S : Set ℝ) : Tendsto (fun t : ℝ ↦ m - (γc / 2) * t) (𝓝[S] 0) (𝓝 m) := by
        simpa using (tendsto_const_nhds (x := m)).sub
          ((tendsto_const_nhds (x := γc / 2)).mul (continuousWithinAt_id (s := S) (x := 0)))
      have hL : limUnder (𝓝[<] 0) (deriv (P k)) ≤ m := le_of_tendsto_of_tendsto
        (dl0 hK hγc (hP k)) (hmt _) (eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ by
          have hs := (lt_div_iff₀ (sub_pos.mpr ht)).mp (slope_def_field (P k) t 0 ▸
            hc.deriv_lt_slope (mem_univ t) (mem_univ 0) ht (hPs.differentiableAt ht.ne))
          exact le_of_mul_le_mul_right (by linarith [hineq t, hs]) (neg_pos.mpr ht))
      have hR : m ≤ limUnder (𝓝[>] 0) (deriv (P k)) := le_of_tendsto_of_tendsto (hmt _)
        (dr0 hK hγc (hP k)) (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
          have hs : P k t - P k 0 < deriv (P k) t * t := (div_lt_iff₀ ht).mp (by
            simpa [slope_def_field] using
              hc.slope_lt_deriv (mem_univ 0) (mem_univ t) ht (hPs.differentiableAt ht.ne'))
          exact le_of_mul_le_mul_right (by linarith [hineq t, hs]) ht)
      exact ⟨(leftSlopeLim_lt_leftZeroDeriv hK hγc (hP k)).trans_le (EReal.coe_le_coe_iff.mpr hL),
        (EReal.coe_le_coe_iff.mpr hR).trans_lt (rightZeroDeriv_lt_rightSlopeLim hK hγc (hP k))⟩
    · have hd : HasDerivAt (fun x ↦ -P k x + m * x - (γc / 2) * (x - nbar k) ^ 2)
          (-deriv (P k) (nbar k) + m) (nbar k) := by
        refine (((hPs.differentiableAt hk0).hasDerivAt.fun_neg.fun_add ((hasDerivAt_id' _).const_mul
          m)).fun_sub ((((hasDerivAt_id' _).sub_const (nbar k)).fun_pow 2).const_mul (γc / 2))).congr_deriv ?_
        ring
      have hmax : IsMaxOn (fun x ↦ -P k x + m * x - (γc / 2) * (x - nbar k) ^ 2) univ
          (nbar k) := fun x _ ↦ by
        have := hineq (x - nbar k); rw [add_sub_cancel] at this; dsimp; linarith
      exact (show deriv (P k) (nbar k) = m by
          linarith [(hmax.isLocalMax univ_mem).hasDerivAt_eq_zero hd]) ▸
        ⟨leftSlopeLim_lt_deriv hK hγc (hP k) hk0, deriv_lt_rightSlopeLim hK hγc (hP k) hk0⟩
  let ⟨k₁, hk₁⟩ := exists_argmax_compatLeftLim (by omega : 1 ≤ K) P
  let ⟨k₂, hk₂⟩ := exists_argmin_compatRightLim (by omega : 1 ≤ K) P
  exact (hk₁ ▸ (hmem k₁).1).trans (hk₂ ▸ (hmem k₂).2)
end
private lemma comp_adm {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (h : AreCompatible K γc P) :
    ∀ k, IsAdmissible K γc (P k) := (areCompatible_iff.mp h).1
private lemma comp_lim {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
    (h : AreCompatible K γc P) : compatLeftLim P < compatRightLim P :=
  (areCompatible_iff_slopeLims hK hγc (comp_adm h)).mp h

section
variable {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
  (hcomp : AreCompatible K γc P)
include hK hγc hcomp
/-- Under `AreCompatible K γc P`, `optTradeHet K γc P y` maximizes `clientPayoff K γc P y`. -/
private theorem isMaxOn_optTradeHet (y : ℝ) :
    IsMaxOn (clientPayoff K γc P y) univ (optTradeHet K γc P y) :=
  optTradeHet_isMaxOn ⟨_, (hetMarginal_isMaxOn_and_unique hK hγc (comp_adm hcomp)
    (comp_lim hK hγc hcomp) y).1⟩
/-- Under `AreCompatible K γc P`, any maximizer of `clientPayoff K γc P y` is `optTradeHet`. -/
private theorem eq_optTradeHet_of_isMaxOn {y : ℝ} {n : Fin K → ℝ}
    (hn : IsMaxOn (clientPayoff K γc P y) univ n) : n = optTradeHet K γc P y :=
  let h := hetMarginal_isMaxOn_and_unique hK hγc (comp_adm hcomp) (comp_lim hK hγc hcomp) y
  (h.2 n hn).trans (h.2 _ (isMaxOn_optTradeHet hK hγc hcomp y)).symm
/-- **Theorem 2.8(a) (`\label{thm:schedules het}`)**: unique maximizer on `ℝ^K`. -/
private theorem thm_schedules_het_unique (y : ℝ) :
    ∃! n : Fin K → ℝ, IsMaxOn (clientPayoff K γc P y) Set.univ n :=
  ⟨optTradeHet K γc P y, isMaxOn_optTradeHet hK hγc hcomp y,
    fun _ hn ↦ eq_optTradeHet_of_isMaxOn hK hγc hcomp hn⟩
private lemma optTradeHet_eq_hetMarginal (y : ℝ) (k : Fin K) :
    optTradeHet K γc P y k = (marginalInv (P k) (hetMarginal K γc P y : EReal)).toReal :=
  congrFun ((hetMarginal_isMaxOn_and_unique hK hγc (comp_adm hcomp)
    (comp_lim hK hγc hcomp) y).2 _ (isMaxOn_optTradeHet hK hγc hcomp y)) k
private lemma deriv_optTradeHet_eq_hetMarginal {y : ℝ} {k : Fin K}
    (hk : optTradeHet K γc P y k ≠ 0) :
    deriv (P k) (optTradeHet K γc P y k) = hetMarginal K γc P y := by
  have hm := hetMarginal_spec hK hγc (comp_adm hcomp) (comp_lim hK hγc hcomp) y
  rw [optTradeHet_eq_hetMarginal hK hγc hcomp y k] at hk ⊢
  exact deriv_toReal_marginalInv_of_ne_zero hK hγc (comp_adm hcomp k) ((leftSlopeLim_le_compat P
    k).trans_lt hm.1) (hm.2.1.trans_le (compat_le_rightSlopeLim P k)) hk
/-- **Theorem 2.8(b) (`\label{thm:schedules het}`)**: `optTradeHet K γc P · k` is continuous. -/
private theorem continuous_optTradeHet (k : Fin K) : Continuous (fun y : ℝ ↦ optTradeHet K γc P y k) :=
  have hP := comp_adm hcomp; have hlim := comp_lim hK hγc hcomp
  have himg : hetMarginal K γc P '' univ =
      {m : ℝ | compatLeftLim P < (m : EReal) ∧ (m : EReal) < compatRightLim P} := Set.ext fun m ↦
    ⟨fun ⟨z, _, hz⟩ ↦ let h := hetMarginal_spec hK hγc hP hlim z; hz ▸ ⟨h.1, h.2.1⟩,
      fun h ↦ ⟨hetYield K γc P m, mem_univ _, hetMarginal_eq_of_mem hK hγc hP hlim h.1 h.2 rfl⟩⟩
  (funext fun y ↦ optTradeHet_eq_hetMarginal hK hγc hcomp y k) ▸
    (continuousOn_toReal_marginalInv hK hγc (hP k)).comp_continuous
      (continuous_iff_continuousAt.mpr fun y ↦ continuousAt_of_monotoneOn_of_image_mem_nhds
        ((hetMarginal_strictMono hK hγc hP hlim).monotone.monotoneOn univ) univ_mem
        (himg ▸ (isOpen_Ioo.preimage continuous_coe_real_ereal).mem_nhds
          ⟨(hetMarginal_spec hK hγc hP hlim y).1, (hetMarginal_spec hK hγc hP hlim y).2.1⟩))
      fun y ↦ ⟨(leftSlopeLim_le_compat P k).trans_lt (hetMarginal_spec hK hγc hP hlim y).1,
        (hetMarginal_spec hK hγc hP hlim y).2.1.trans_le (compat_le_rightSlopeLim P k)⟩
/-- **Theorem 2.8(b) (`\label{thm:schedules het}`)**: `optTradeHet K γc P · k` is monotone. -/
private theorem monotone_optTradeHet (k : Fin K) :
    Monotone (fun y : ℝ ↦ optTradeHet K γc P y k) := fun y₁ y₂ hle ↦ by
  have hP := comp_adm hcomp; have hlim := comp_lim hK hγc hcomp; dsimp only
  rw [optTradeHet_eq_hetMarginal hK hγc hcomp y₁ k, optTradeHet_eq_hetMarginal hK hγc hcomp y₂ k]
  exact toReal_marginalInv_mono_of_compat hK hγc hP k ((hetMarginal_strictMono hK hγc hP
    hlim).monotone hle) (hetMarginal_spec hK hγc hP hlim y₁).1
    (hetMarginal_spec hK hγc hP hlim y₂).2.1
/-- **Theorem 2.8(b)**: `optTradeHet K γc P · k` strictly increases on `{y | optTradeHet ≠ 0}`. -/
private theorem strictMonoOn_optTradeHet_tradeSet (k : Fin K) :
    StrictMonoOn (fun y : ℝ ↦ optTradeHet K γc P y k) {y : ℝ | optTradeHet K γc P y k ≠ 0} :=
  fun _ hy₁ _ hy₂ hlt ↦ not_le.mp fun hle ↦
  (hetMarginal_strictMono hK hγc (comp_adm hcomp) (comp_lim hK hγc hcomp) hlt).not_ge
    (deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hy₁ ▸ deriv_optTradeHet_eq_hetMarginal hK hγc
      hcomp hy₂ ▸ (deriv_strictMonoOn_of_isAdmissible hK hγc (comp_adm hcomp k)).monotoneOn
        hy₂ hy₁ hle)
/-- First-order condition for `optTradeHet K γc P y`: `P'_k(n_k) + γc ∑_j n_j = y` (`n_k ≠ 0`). -/
private theorem optTradeHet_foc {y : ℝ} {k : Fin K} (hk : optTradeHet K γc P y k ≠ 0) :
    deriv (P k) (optTradeHet K γc P y k) + γc * ∑ j : Fin K, optTradeHet K γc P y j = y := by
  rw [deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hk, Finset.sum_congr rfl fun j _ ↦
    optTradeHet_eq_hetMarginal hK hγc hcomp y j]
  exact (hetMarginal_spec hK hγc (comp_adm hcomp) (comp_lim hK hγc hcomp) y).2.2
/-- Whenever dealers `k, j` have nonzero optimal trades at `y`, their marginal prices agree. -/
private theorem optTradeHet_deriv_eq {y : ℝ} {k j : Fin K} (hk : optTradeHet K γc P y k ≠ 0)
    (hj : optTradeHet K γc P y j ≠ 0) :
    deriv (P k) (optTradeHet K γc P y k) = deriv (P j) (optTradeHet K γc P y j) := by
  linarith [optTradeHet_foc hK hγc hcomp hk, optTradeHet_foc hK hγc hcomp hj]
/-- Expresses every dealer `j`'s trade at `y` via `(P'_j)⁻¹(P'_k(n_k(y)))` when `n_k(y) ≠ 0`. -/
private theorem optTradeHet_eq_marginalInv_of_ne_zero {y : ℝ} {k : Fin K}
    (hk : optTradeHet K γc P y k ≠ 0) (j : Fin K) :
    optTradeHet K γc P y j =
      (marginalInv (P j) ((deriv (P k) (optTradeHet K γc P y k) : ℝ) : EReal)).toReal := by
  rw [deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hk, optTradeHet_eq_hetMarginal hK hγc hcomp]
/-- Inverse-marginal FOC (`July26.tex:701`): `y = P'_k(n_k) + γc n_k + γc ∑_{j≠k} (P'_j)⁻¹`. -/
private theorem optTradeHet_foc_erase {y : ℝ} {k : Fin K} (hk : optTradeHet K γc P y k ≠ 0) :
    y = deriv (P k) (optTradeHet K γc P y k) + γc * optTradeHet K γc P y k +
      γc * ∑ j ∈ Finset.univ.erase k,
        (marginalInv (P j) ((deriv (P k) (optTradeHet K γc P y k) : ℝ) : EReal)).toReal := by
  have hf := optTradeHet_foc hK hγc hcomp hk; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    Finset.sum_congr rfl fun j _ ↦ optTradeHet_eq_marginalInv_of_ne_zero hK hγc hcomp hk j] at hf
  linarith
/-- **Theorem 2.8(c) (`\label{thm:schedules het}`, derivative form)**: active image. -/
private theorem image_optTradeHet_tradeSet_eq_deriv (k : Fin K) :
    (fun y : ℝ ↦ optTradeHet K γc P y k) '' {y : ℝ | optTradeHet K γc P y k ≠ 0} =
      {n : ℝ | n ≠ 0 ∧ compatLeftLim P < ((deriv (P k) n : ℝ) : EReal) ∧
        ((deriv (P k) n : ℝ) : EReal) < compatRightLim P} := by
  have hP := comp_adm hcomp; have hlim := comp_lim hK hγc hcomp
  ext n; simp only [mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨y, hy, rfl⟩; have hm := hetMarginal_spec hK hγc hP hlim y
    exact ⟨hy, deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hy ▸ hm.1,
      deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hy ▸ hm.2.1⟩
  · rintro ⟨hn, hL, hR⟩; let y := hetYield K γc P (deriv (P k) n)
    have hq : optTradeHet K γc P y k = n := by rw [optTradeHet_eq_hetMarginal hK hγc hcomp y k,
      hetMarginal_eq_of_mem hK hγc hP hlim hL hR rfl, marginalInv_deriv hK hγc (hP k) hn,
      EReal.toReal_coe]
    exact ⟨y, hq ▸ hn, hq⟩
/-- **Theorem 2.8(c) (`\label{thm:schedules het}`, `July26.tex:270`)**: image of active set. -/
private theorem image_optTradeHet_tradeSet (k : Fin K) :
    (fun y : ℝ ↦ optTradeHet K γc P y k) '' {y : ℝ | optTradeHet K γc P y k ≠ 0} =
      {n : ℝ | n ≠ 0 ∧ marginalInv (P k) (compatLeftLim P) < (n : EReal) ∧
        (n : EReal) < marginalInv (P k) (compatRightLim P)} := by
  have hP := comp_adm hcomp; have hlim := comp_lim hK hγc hcomp
  rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k]; ext n; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hn ↦ and_congr ?_ ?_
  · rcases eq_or_ne (compatLeftLim P) ⊥ with hbot | hnbot
    · rw [hbot, marginalInv_of_le_leftSlopeLim hK hγc (hP k) bot_le]; exact ⟨fun _ ↦
        EReal.bot_lt_coe n, fun _ ↦ bot_le.trans_lt (leftSlopeLim_lt_deriv hK hγc (hP k) hn)⟩
    · rw [← EReal.coe_toReal (hlim.trans_le le_top).ne hnbot]
      exact (marginalInv_lt_iff_lt_deriv hK hγc (hP k) hn).symm
  · rcases eq_or_ne (compatRightLim P) ⊤ with htop | hntop
    · rw [htop, marginalInv_of_rightSlopeLim_le hK hγc (hP k) le_top]; exact ⟨fun _ ↦
        EReal.coe_lt_top n, fun _ ↦ (deriv_lt_rightSlopeLim hK hγc (hP k) hn).trans_le le_top⟩
    · rw [← EReal.coe_toReal hntop (bot_le.trans_lt hlim).ne']
      exact (lt_marginalInv_iff_deriv_lt hK hγc (hP k) hn).symm
end
end HeterogeneousClientTheorem28

section ExampleA1
/-- First price schedule `P_1(x) = ∫_0^x arctan(t) dt` in Example A.1 (`\label{ex:counter}`). -/
private noncomputable def exCounterP1 (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.arctan t
/-- Definitional unfolding lemma for `exCounterP1`. -/
private theorem exCounterP1_def (x : ℝ) : exCounterP1 x = ∫ t in (0 : ℝ)..x, Real.arctan t := by rfl
/-- Second price schedule `P_2(x) = ∫_0^x (arctan(t) + π) dt` in Example A.1. -/
private noncomputable def exCounterP2 (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (Real.arctan t + Real.pi)
/-- Definitional unfolding lemma for `exCounterP2`. -/
private theorem exCounterP2_def (x : ℝ) :
    exCounterP2 x = ∫ t in (0 : ℝ)..x, (Real.arctan t + Real.pi) := by rfl
private noncomputable def exAux (c x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (Real.arctan t + c)
private lemma exAux_props {γc : ℝ} (hγc : 0 < γc) (c : ℝ) : IsAdmissible 2 γc (exAux c) ∧
    leftSlopeLim (exAux c) = ((-Real.pi / 2 + c : ℝ) : EReal) ∧
    rightSlopeLim (exAux c) = ((Real.pi / 2 + c : ℝ) : EReal) := by
  have h1 x : HasDerivAt (exAux c) (Real.arctan x + c) x :=
    ((Real.continuous_arctan.add continuous_const).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hc : Continuous (exAux c) := continuous_iff_continuousAt.mpr fun x ↦ (h1 x).continuousAt
  have hd : deriv (exAux c) = fun x ↦ Real.arctan x + c := funext fun x ↦ (h1 x).deriv
  have hc2 : ContDiff ℝ 2 (exAux c) := (show (2 : WithTop ℕ∞) = 1 + 1 from rfl) ▸
    contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (h1 x).differentiableAt, fun h ↦ absurd h (by decide),
      hd ▸ (Real.contDiff_arctan.of_le le_top).add contDiff_const⟩
  have ha : IsAdmissible 2 γc (exAux c) := (isAdmissible_two_le_iff (K := 2) le_rfl hγc).mpr
    ⟨isPriceSchedule_iff.mpr ⟨hc, intervalIntegral.integral_same, hc2.contDiffOn⟩,
      StrictMono.strictConvexOn_univ_of_deriv hc fun _ _ h ↦ by
        rw [hd]; linarith [Real.arctan_strictMono h]⟩
  refine ⟨ha, tendsto_nhds_unique (tendsto_deriv_atBot_leftSlopeLim (K := 2) le_rfl hγc ha)
      (EReal.tendsto_coe.mpr ?_), tendsto_nhds_unique (tendsto_deriv_atTop_rightSlopeLim (K := 2)
      le_rfl hγc ha) (EReal.tendsto_coe.mpr ?_)⟩
  · rw [hd, neg_div]
    exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).add tendsto_const_nhds
  · rw [hd]
    exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).add tendsto_const_nhds
private lemma exCounterP1_eq : exCounterP1 = exAux 0 :=
  funext fun _ ↦ by simp [exCounterP1_def, exAux]
private lemma exCounterP2_eq : exCounterP2 = exAux Real.pi := funext exCounterP2_def
/-- `exCounterP1` is admissible for `K = 2` dealers and any `γc > 0`. -/
private theorem isAdmissible_exCounterP1 {γc : ℝ} (hγc : 0 < γc) : IsAdmissible 2 γc exCounterP1 :=
  exCounterP1_eq ▸ (exAux_props hγc 0).1
/-- `exCounterP2` is admissible for `K = 2` dealers and any `γc > 0`. -/
private theorem isAdmissible_exCounterP2 {γc : ℝ} (hγc : 0 < γc) : IsAdmissible 2 γc exCounterP2 :=
  exCounterP2_eq ▸ (exAux_props hγc Real.pi).1
/-- `leftSlopeLim exCounterP1 = (-π / 2 : EReal)`. -/
private theorem leftSlopeLim_exCounterP1 : leftSlopeLim exCounterP1 = ((-Real.pi / 2 : ℝ) : EReal) := by
  rw [exCounterP1_eq, (exAux_props one_pos 0).2.1, add_zero]
/-- `rightSlopeLim exCounterP1 = (π / 2 : EReal)`. -/
private theorem rightSlopeLim_exCounterP1 : rightSlopeLim exCounterP1 = ((Real.pi / 2 : ℝ) : EReal) := by
  rw [exCounterP1_eq, (exAux_props one_pos 0).2.2, add_zero]
/-- `leftSlopeLim exCounterP2 = (π / 2 : EReal)`. -/
private theorem leftSlopeLim_exCounterP2 : leftSlopeLim exCounterP2 = ((Real.pi / 2 : ℝ) : EReal) := by
  rw [exCounterP2_eq, (exAux_props one_pos Real.pi).2.1]; congr 1; ring
/-- `rightSlopeLim exCounterP2 = (3 * π / 2 : EReal)`. -/
private theorem rightSlopeLim_exCounterP2 :
    rightSlopeLim exCounterP2 = ((3 * Real.pi / 2 : ℝ) : EReal) := by
  rw [exCounterP2_eq, (exAux_props one_pos Real.pi).2.2]; congr 1; ring
/-- **Example A.1 (`\label{ex:counter}`, `July26.tex:659-665`)**: incompatible admissible pair. -/
private theorem not_areCompatible_exCounter {γc : ℝ} (hγc : 0 < γc) :
    ¬ AreCompatible 2 γc ![exCounterP1, exCounterP2] := fun hcomp ↦
  have hP := Fin.forall_fin_two.mpr ⟨isAdmissible_exCounterP1 hγc, isAdmissible_exCounterP2 hγc⟩
  have hlt := (areCompatible_iff_slopeLims (K := 2) le_rfl hγc hP).mp hcomp
  have h1 := leftSlopeLim_exCounterP2 ▸ leftSlopeLim_le_compat ![exCounterP1, exCounterP2] 1
  have h2 := rightSlopeLim_exCounterP1 ▸ compat_le_rightSlopeLim ![exCounterP1, exCounterP2] 0
  (h1.trans_lt (hlt.trans_le h2)).false
end ExampleA1

section RepairedLemmaA2
variable {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
  (hcomp : AreCompatible K γc P)
include hK hγc hcomp
/-- **Repaired Lemma A.2(2)**: signed and symmetric lower bounds (cf. `July26.tex:680`). -/
private theorem lem_oli_estimate_lower (k : Fin K) (y : ℝ) :
    let n := optTradeHet K γc P y k; let p0m := limUnder (𝓝[<] 0) (deriv (P k))
    let p0p := limUnder (𝓝[>] 0) (deriv (P k))
    n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) ≤ P k n ∧
      n * ((p0m + p0p) / 2) ≤ P k n ∧ -max |p0m| |p0p| * |n| ≤ P k n := by
  dsimp only; set n := optTradeHet K γc P y k
  set p0m := limUnder (𝓝[<] 0) (deriv (P k)); set p0p := limUnder (𝓝[>] 0) (deriv (P k))
  have hPk := comp_adm hcomp k; have hle0 := leftZeroDeriv_le_rightZeroDeriv hK hγc hPk
  have hsub {m : ℝ} (h1 : p0m ≤ m) (h2 : m ≤ p0p) : m * n ≤ P k n := by
    simpa [hPk.isPriceSchedule.map_zero] using (convex_zero_mul_le hK hγc hPk h1 h2 (n := n)).1
  have hsharp : n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) ≤ P k n := by
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [abs_of_neg hn]; linarith [hsub le_rfl hle0]
    · simp [hn, hPk.isPriceSchedule.map_zero]
    · rw [abs_of_pos hn]; linarith [hsub hle0 le_rfl]
  have hb1 : -max |p0m| |p0p| ≤ (p0m + p0p) / 2 := by
    linarith [neg_le_abs p0m, neg_le_abs p0p, le_max_left |p0m| |p0p|, le_max_right |p0m| |p0p|]
  have hb2 : (p0m + p0p) / 2 ≤ max |p0m| |p0p| := by
    linarith [le_abs_self p0m, le_abs_self p0p, le_max_left |p0m| |p0p|, le_max_right |p0m| |p0p|]
  have hc := neg_le_abs (n * ((p0m + p0p) / 2)); rw [abs_mul, mul_comm |n|] at hc
  have hnn : 0 ≤ |n| * ((p0p - p0m) / 2) := mul_nonneg (abs_nonneg n) (by linarith)
  exact ⟨hsharp, by linarith, by nlinarith [abs_nonneg n, abs_le.mpr ⟨hb1, hb2⟩]⟩
/-- Lemma A.2(2) upper bound anchored at `m₀ ∈ (compatLeftLim P, compatRightLim P)`. -/
private theorem lem_oli_estimate_upper_of_mem_Ioo (k : Fin K) {m₀ : ℝ}
    (hm₀L : compatLeftLim P < (m₀ : EReal)) (hm₀R : (m₀ : EReal) < compatRightLim P) (y : ℝ) :
    let B := ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m₀ : EReal)).toReal
    let n₀ := (marginalInv (P k) (m₀ : EReal)).toReal
    P k (optTradeHet K γc P y k) ≤
      y ^ 2 / (2 * γc) + max ((γc / 2) * B ^ 2) (|m₀| * |n₀|) := by
  dsimp only; set n := optTradeHet K γc P y k; set m := deriv (P k) n
  set B := ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m₀ : EReal)).toReal
  set n₀ := (marginalInv (P k) (m₀ : EReal)).toReal
  have hP := comp_adm hcomp; have hy2 : 0 ≤ y ^ 2 / (2 * γc) := by positivity
  rcases eq_or_ne n 0 with hn0 | hn_ne
  · rw [hn0, (hP k).isPriceSchedule.map_zero]
    exact add_nonneg hy2 ((mul_nonneg (abs_nonneg m₀) (abs_nonneg n₀)).trans (le_max_right _ _))
  have hm_sp := hetMarginal_spec hK hγc hP (comp_lim hK hγc hcomp) y
  have hd : m = hetMarginal K γc P y := deriv_optTradeHet_eq_hetMarginal hK hγc hcomp hn_ne
  have hP_le : P k n ≤ m * n := by linarith [(convex_deriv_mul_sub_le hK hγc (hP k) hn_ne
    (n := 0)).1, (hP k).isPriceSchedule.map_zero]
  have hn_inv : n = (marginalInv (P k) (m : EReal)).toReal := by
    rw [marginalInv_deriv hK hγc (hP k) hn_ne, EReal.toReal_coe]
  have hm_n : m * n = y * n - γc * n ^ 2 - (γc * ∑ j ∈ Finset.univ.erase k,
      (marginalInv (P j) (m : EReal)).toReal) * n := by
    linear_combination -n * optTradeHet_foc_erase hK hγc hcomp hn_ne
  suffices h : -(γc * ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m : EReal)).toReal) * n ≤
      -(γc * B) * n ∨ (m * n ≤ m₀ * n ∧ |n| ≤ |n₀|) by
    rcases h with h | ⟨hmn, ha⟩
    · have h1 : y * n - (γc / 2) * n ^ 2 ≤ y ^ 2 / (2 * γc) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (γc * n - y)]
      linarith [mul_nonneg (half_pos hγc).le (sq_nonneg (n + B)),
        le_max_left ((γc / 2) * B ^ 2) (|m₀| * |n₀|)]
    · have h2 : m₀ * n ≤ |m₀| * |n| := (le_abs_self (m₀ * n)).trans (by rw [abs_mul])
      linarith [hmn.trans (h2.trans (mul_le_mul_of_nonneg_left ha (abs_nonneg m₀))),
        le_max_right ((γc / 2) * B ^ 2) (|m₀| * |n₀|)]
  let mono j {a b : ℝ} (hab : a ≤ b) (ha : compatLeftLim P < (a : EReal))
      (hb : (b : EReal) < compatRightLim P) :=
    toReal_marginalInv_mono_of_compat hK hγc hP j hab ha hb
  rcases lt_or_gt_of_ne hn_ne with hn_neg | hn_pos
  · rcases le_or_gt m m₀ with h | h
    · have hs : ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m : EReal)).toReal ≤ B :=
        Finset.sum_le_sum fun j _ ↦ mono j h (hd ▸ hm_sp.1) hm₀R
      have hmul := mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hs hγc.le) hn_neg.le
      exact Or.inl (by linarith)
    · have hk := mono k h.le hm₀L (hd ▸ hm_sp.2.1)
      refine Or.inr ⟨by nlinarith, ?_⟩; rw [abs_of_neg hn_neg, hn_inv]
      linarith [neg_le_abs n₀]
  · rcases le_or_gt m₀ m with h | h
    · have hs : B ≤ ∑ j ∈ Finset.univ.erase k, (marginalInv (P j) (m : EReal)).toReal :=
        Finset.sum_le_sum fun j _ ↦ mono j h hm₀L (hd ▸ hm_sp.2.1)
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hγc.le) hn_pos.le
      exact Or.inl (by linarith)
    · refine Or.inr ⟨by nlinarith, ?_⟩; rw [abs_of_pos hn_pos, hn_inv]
      exact (mono k h.le (hd ▸ hm_sp.1) hm₀R).trans (le_abs_self n₀)
/-- **Repaired Lemma A.2(2) (general)**: universal linear lower + quadratic upper bound. -/
private theorem lem_oli_estimate_general (k : Fin K) :
    (∀ y : ℝ,
      let n := optTradeHet K γc P y k; let p0m := limUnder (𝓝[<] 0) (deriv (P k))
      let p0p := limUnder (𝓝[>] 0) (deriv (P k))
      n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) ≤ P k n ∧
        n * ((p0m + p0p) / 2) ≤ P k n ∧ -max |p0m| |p0p| * |n| ≤ P k n) ∧
      ∃ C : ℝ, ∀ y : ℝ, P k (optTradeHet K γc P y k) ≤ y ^ 2 / (2 * γc) + C :=
  let ⟨_, hm₀L, hm₀R⟩ := EReal.exists_between_coe_real (comp_lim hK hγc hcomp)
  ⟨lem_oli_estimate_lower hK hγc hcomp k,
    _, lem_oli_estimate_upper_of_mem_Ioo hK hγc hcomp k hm₀L hm₀R⟩
/-- **Repaired Lemma A.2(2) (`0 ∈ (compatLeftLim P, compatRightLim P)`, `July26.tex:680`)**. -/
private theorem lem_oli_estimate_zero_mem (h0L : compatLeftLim P < (0 : EReal))
    (h0R : (0 : EReal) < compatRightLim P) (k : Fin K) (y : ℝ) :
    let n := optTradeHet K γc P y k; let p0m := limUnder (𝓝[<] 0) (deriv (P k))
    let p0p := limUnder (𝓝[>] 0) (deriv (P k))
    n * ((p0m + p0p) / 2) + |n| * ((p0p - p0m) / 2) ≤ P k n ∧
      n * ((p0m + p0p) / 2) ≤ P k n ∧ -max |p0m| |p0p| * |n| ≤ P k n ∧
      P k n ≤ y ^ 2 / (2 * γc) +
        (γc / 2) * (∑ j ∈ Finset.univ.erase k, (marginalInv (P j) 0).toReal) ^ 2 := by
  have hlow := lem_oli_estimate_lower hK hγc hcomp k y
  have hup := lem_oli_estimate_upper_of_mem_Ioo hK hγc hcomp k (m₀ := 0) h0L h0R y
  simp only [abs_zero, zero_mul, EReal.coe_zero,
    max_eq_left (mul_nonneg (half_pos hγc).le (sq_nonneg _))] at hup
  exact ⟨hlow.1, hlow.2.1, hlow.2.2, hup⟩
end RepairedLemmaA2

section HelpersAndLinearBounds

private lemma assMon_parts {f g : ℝ → ℝ} (hMon : AssMon f g) :
    (∀ y, 0 < f y) ∧ Continuous f ∧ Integrable f volume ∧
      Integrable (fun y ↦ y ^ 2 * f y) volume := by
  rw [assMon_def, assMonLiteral_def] at hMon
  rcases hMon with ⟨⟨h1, h2, h3, _, h5, _⟩, _⟩; exact ⟨h1, h2, h3, h5⟩

private lemma integrable_gf {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    Integrable (fun y ↦ g y * f y) volume ∧ Integrable (fun y ↦ g y ^ 2 * f y) volume := by
  rcases assG_iff.mp hG with ⟨hg_cd, C, _, hCg⟩
  have h1 : Integrable (fun y ↦ |y| * f y) volume := (hf_int.add hf2_int).mono'
    (continuous_abs.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, (hf_pos y).le])
  refine ⟨((hf_int.add h1).const_mul C).mono' (hg_cd.continuous.mul hf_cont).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
        exact (mul_le_mul_of_nonneg_right (hCg y) (hf_pos y).le).trans_eq (by ring)),
    ((hf_int.add hf2_int).const_mul (2 * C ^ 2)).mono'
      ((hg_cd.continuous.pow 2).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
        have hb : g y ^ 2 ≤ (C * (1 + |y|)) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCg y) 2
        exact (mul_le_mul_of_nonneg_right (show g y ^ 2 ≤ 2 * C ^ 2 * (1 + y ^ 2) by
          nlinarith [hb, sq_nonneg (|y| - 1), sq_abs y, sq_nonneg C])
          (hf_pos y).le).trans_eq (by ring))⟩

private lemma eff_pos_and_deriv {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      (∀ y, HasDerivAt (effCDF f) (f y) y) ∧ (∀ y, HasDerivAt (effSurvival f) (-f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Iic x, g t * f t) (g y * f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, g t * f t) (-(g y * f y)) y) := by
  obtain ⟨hgf_int, _⟩ := integrable_gf hG hf_pos hf_cont hf_int hf2_int
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Set.Ioc a b ⊆ s) :
      0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hIic {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Iic x, h t) (h y) y :=
    (show (fun x ↦ ∫ t in Set.Iic x, h t) = fun x ↦ (∫ t in Set.Iic (0 : ℝ), h t) +
        ∫ t in (0 : ℝ)..x, h t from funext fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [← Iic_union_Ioc_eq_Iic hx, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn, intervalIntegral.integral_of_le hx]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := x) (b := x) (c := 0) le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn
        rw [Iic_union_Ioc_eq_Iic hx] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]; linarith) ▸
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).const_add _
  have hIoi {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, h t) (-h y) y :=
    (show (fun x ↦ ∫ t in Set.Ioi x, h t) = fun x ↦ (∫ t, h t) - ∫ t in Set.Iic x, h t from
      funext fun x ↦ by
        have hs := integral_add_compl (measurableSet_Iic (a := x)) hi
        rw [Set.compl_Iic] at hs; linarith) ▸ ((hIic hc hi y).const_sub _).congr_deriv (by ring)
  have hgf_c := (assG_iff.mp hG).1.continuous.mul hf_cont
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    fun y ↦ (hIic hf_cont hf_int y).congr_of_eventuallyEq (Eventually.of_forall (effCDF_def f)),
    fun y ↦ (hIoi hf_cont hf_int y).congr_of_eventuallyEq
      (Eventually.of_forall (effSurvival_def f)),
    fun y ↦ hIic hgf_c hgf_int y, fun y ↦ hIoi hgf_c hgf_int y⟩

private lemma areCompatible_const_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) :
    AreCompatible K γc (fun _ : Fin K ↦ P) := by
  have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  refine (areCompatible_iff_slopeLims hK hγc (fun _ ↦ hP)).mpr ?_
  rw [compatLeftLim_def, compatRightLim_def, iSup_const, iInf_const]
  exact (leftSlopeLim_lt_leftZeroDeriv hK hγc hP).trans_le
    ((EReal.coe_le_coe_iff.mpr (leftZeroDeriv_le_rightZeroDeriv hK hγc hP)).trans
      (rightZeroDeriv_lt_rightSlopeLim hK hγc hP).le)

private lemma optTradeHet_const_eq_optTradeSym {K : ℕ} {γc : ℝ} {P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) (y : ℝ) (k : Fin K) :
    optTradeHet K γc (fun _ : Fin K ↦ P) y k = optTradeSym K γc P y := by
  have hcomp := areCompatible_const_of_isAdmissible hK hγc hP
  have hmax : IsMaxOn (clientPayoff K γc (fun _ : Fin K ↦ P) y) univ
      (fun _ ↦ optTradeSym K γc P y) := fun v hv ↦ by
    simpa only [clientPayoffSym_apply, clientPayoff_apply] using
      hP.isMaxOn_optTradeSym (by omega : 1 ≤ K) y hv
  exact (congrFun (eq_optTradeHet_of_isMaxOn hK hγc hcomp hmax) k).symm

/-- Universal linear bound on heterogeneous optimal trades anchored at any `m₀` inside
`(compatLeftLim P, compatRightLim P)` (`July26.tex:868`). -/
private theorem optTradeHet_abs_le_linear_of_mem_Ioo {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hcomp : AreCompatible K γc P) {m₀ : ℝ}
    (hm₀L : compatLeftLim P < (m₀ : EReal)) (hm₀R : (m₀ : EReal) < compatRightLim P)
    (y : ℝ) (k : Fin K) :
    |optTradeHet K γc P y k| ≤
      (|y| + |m₀|) / γc + ∑ j : Fin K, |(marginalInv (P j) (m₀ : EReal)).toReal| := by
  let n := optTradeHet K γc P y
  let n₀ : Fin K → ℝ := fun j ↦ (marginalInv (P j) (m₀ : EReal)).toReal
  have hS_nn : 0 ≤ ∑ j : Fin K, |n₀ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases eq_or_ne (n k) 0 with hk0 | hk
  · rw [show optTradeHet K γc P y k = 0 from hk0, abs_zero]; positivity
  have hP := (areCompatible_iff.mp hcomp).1
  let m := deriv (P k) (n k)
  have him : n k ∈ (fun z : ℝ ↦ optTradeHet K γc P z k) ''
      {z : ℝ | optTradeHet K γc P z k ≠ 0} := ⟨y, hk, rfl⟩
  rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k] at him
  rcases him with ⟨_, hmL, hmR⟩
  have hle_left (j : Fin K) : leftSlopeLim (P j) ≤ compatLeftLim P := by
    rw [compatLeftLim_def]; exact le_iSup (leftSlopeLim ∘ P) j
  have hle_right (j : Fin K) : compatRightLim P ≤ rightSlopeLim (P j) := by
    rw [compatRightLim_def]; exact iInf_le (rightSlopeLim ∘ P) j
  have hm_eq (j : Fin K) : n j = (marginalInv (P j) (m : EReal)).toReal :=
    optTradeHet_eq_marginalInv_of_ne_zero hK hγc hcomp hk j
  have hmono_le (j : Fin K) (hmm : m ≤ m₀) : n j ≤ n₀ j := by
    rw [hm_eq j]
    exact EReal.toReal_le_toReal (monotone_marginalInv (P j) (EReal.coe_le_coe_iff.mpr hmm))
      (marginalInv_ne_bot_of_mem_Ioo hK hγc (hP j) ((hle_left j).trans_lt hmL))
      (marginalInv_ne_top_of_mem_Ioo hK hγc (hP j) (hm₀R.trans_le (hle_right j)))
  have hmono_ge (j : Fin K) (hmm : m₀ ≤ m) : n₀ j ≤ n j := by
    rw [hm_eq j]
    exact EReal.toReal_le_toReal (monotone_marginalInv (P j) (EReal.coe_le_coe_iff.mpr hmm))
      (marginalInv_ne_bot_of_mem_Ioo hK hγc (hP j) ((hle_left j).trans_lt hm₀L))
      (marginalInv_ne_top_of_mem_Ioo hK hγc (hP j) (hmR.trans_le (hle_right j)))
  have hfoc : m + γc * n k + γc * ∑ j ∈ Finset.univ.erase k, n j = y := by
    have h1 := optTradeHet_foc hK hγc hcomp hk
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h1
    dsimp [m, n]; linarith
  have hsum_abs : |∑ j ∈ Finset.univ.erase k, n₀ j| ≤ ∑ j : Fin K, |n₀ j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ abs_nonneg _)
  have hk_le : |n₀ k| ≤ ∑ j : Fin K, |n₀ j| :=
    Finset.single_le_sum (f := fun j ↦ |n₀ j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
  rcases lt_or_gt_of_ne hk with hn_neg | hn_pos
  · rw [abs_of_neg hn_neg]
    rcases le_or_gt m₀ m with hmm | hmm
    · have h1 := hmono_ge k hmm; have h5 : (0 : ℝ) ≤ (|y| + |m₀|) / γc := by positivity
      linarith [neg_le_abs (n₀ k)]
    · have hsum_le : ∑ j ∈ Finset.univ.erase k, n j ≤ ∑ j ∈ Finset.univ.erase k, n₀ j :=
        Finset.sum_le_sum fun j _ ↦ hmono_le j hmm.le
      have hmul : -γc * n k ≤ m₀ - y + γc * ∑ j ∈ Finset.univ.erase k, n₀ j := by
        have := mul_le_mul_of_nonneg_left hsum_le hγc.le; linarith
      have hdiv : -n k ≤ (m₀ - y) / γc + ∑ j ∈ Finset.univ.erase k, n₀ j := by
        refine le_of_mul_le_mul_left ?_ hγc
        rw [mul_add, mul_div_cancel₀ _ hγc.ne']; linarith
      have hy2 : (m₀ - y) / γc ≤ (|y| + |m₀|) / γc :=
        div_le_div_of_nonneg_right (by linarith [neg_le_abs y, le_abs_self m₀]) hγc.le
      linarith [(le_abs_self _).trans hsum_abs]
  · rw [abs_of_pos hn_pos]
    rcases le_or_gt m m₀ with hmm | hmm
    · have h1 := hmono_le k hmm; have h4 : (0 : ℝ) ≤ (|y| + |m₀|) / γc := by positivity
      linarith [le_abs_self (n₀ k)]
    · have hsum_le : ∑ j ∈ Finset.univ.erase k, n₀ j ≤ ∑ j ∈ Finset.univ.erase k, n j :=
        Finset.sum_le_sum fun j _ ↦ hmono_ge j hmm.le
      have hmul : γc * n k ≤ y - m₀ - γc * ∑ j ∈ Finset.univ.erase k, n₀ j := by
        have := mul_le_mul_of_nonneg_left hsum_le hγc.le; linarith
      have hdiv : n k ≤ (y - m₀) / γc - ∑ j ∈ Finset.univ.erase k, n₀ j := by
        refine le_of_mul_le_mul_left ?_ hγc
        rw [mul_sub, mul_div_cancel₀ _ hγc.ne']; linarith
      have hy2 : (y - m₀) / γc ≤ (|y| + |m₀|) / γc :=
        div_le_div_of_nonneg_right (by linarith [le_abs_self y, neg_le_abs m₀]) hγc.le
      linarith [(neg_le_abs _).trans hsum_abs]

/-- For any compatible profile `P`, `optTradeHet K γc P y k` grows at most linearly in `y`. -/
private theorem exists_linear_bound_optTradeHet {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hcomp : AreCompatible K γc P) :
    ∃ C > (0 : ℝ), ∀ y : ℝ, ∀ k : Fin K, |optTradeHet K γc P y k| ≤ C * (1 + |y|) := by
  have hlim := (areCompatible_iff_slopeLims hK hγc (areCompatible_iff.mp hcomp).1).mp hcomp
  obtain ⟨m₀, hm₀L, hm₀R⟩ := EReal.exists_between_coe_real hlim
  let A := |m₀| / γc + ∑ j : Fin K, |(marginalInv (P j) (m₀ : EReal)).toReal|
  let C := max (1 / γc) (A + 1)
  have hA : 0 ≤ A := add_nonneg (div_nonneg (abs_nonneg _) hγc.le)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun y k ↦ ?_⟩
  have hb := optTradeHet_abs_le_linear_of_mem_Ioo hK hγc hcomp hm₀L hm₀R y k
  have h1 : (|y| + |m₀|) / γc + ∑ j : Fin K, |(marginalInv (P j) (m₀ : EReal)).toReal| =
      (1 / γc) * |y| + A := by dsimp [A]; ring
  have h2 : (1 / γc) * |y| ≤ C * |y| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have h3 : A ≤ C := by linarith [le_max_right (1 / γc) (A + 1)]
  rw [h1] at hb; nlinarith [abs_nonneg y]

private lemma integrable_sq_optTradeHet_aux {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ}
    {f : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hcomp : AreCompatible K γc P)
    (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (k : Fin K) :
    Integrable (fun y ↦ optTradeHet K γc P y k ^ 2 * f y) volume := by
  obtain ⟨C, _, hC⟩ := exists_linear_bound_optTradeHet hK hγc hcomp
  have hn_cont := continuous_optTradeHet hK hγc hcomp k
  refine ((hf_int.add hf2_int).const_mul (2 * C ^ 2)).mono'
    ((hn_cont.pow 2).mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hf_pos y).le]
  have hb1 : optTradeHet K γc P y k ^ 2 ≤ (C * (1 + |y|)) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC y k) 2
  have hb2 : optTradeHet K γc P y k ^ 2 ≤ 2 * C ^ 2 * (1 + y ^ 2) := by
    nlinarith [hb1, sq_nonneg (|y| - 1), sq_abs y, sq_nonneg C]
  exact (mul_le_mul_of_nonneg_right hb2 (hf_pos y).le).trans_eq (by
    dsimp only [Pi.add_apply]; ring)

/-- Under `AssMon f g`, every heterogeneous optimal trade `optTradeHet K γc P · k` for a
compatible profile `P` is square-integrable against `f` (`July26.tex:868`). -/
private theorem integrable_sq_optTradeHet_of_areCompatible {K : ℕ} {γc : ℝ} {P : Fin K → ℝ → ℝ}
    {f g : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hcomp : AreCompatible K γc P)
    (hMon : AssMon f g) (k : Fin K) :
    Integrable (fun y ↦ optTradeHet K γc P y k ^ 2 * f y) volume :=
  let ⟨h1, h2, h3, h4⟩ := assMon_parts hMon
  integrable_sq_optTradeHet_aux hK hγc hcomp h1 h2 h3 h4 k

/-- Every `K ≥ 2` admissible symmetric schedule `P` has `n^P ∈ L²(f)` under `AssMon f g`
(`July26.tex:868`). -/
private theorem integrable_sq_optTradeSym_of_isAdmissible {K : ℕ} {γc : ℝ} {f g P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) (hMon : AssMon f g) :
    Integrable (fun y ↦ optTradeSym K γc P y ^ 2 * f y) volume := by
  rw [show (fun y ↦ optTradeSym K γc P y ^ 2 * f y) =
      fun y ↦ optTradeHet K γc (fun _ : Fin K ↦ P) y ⟨0, by omega⟩ ^ 2 * f y from
    funext fun y ↦ by rw [optTradeHet_const_eq_optTradeSym hK hγc hP y ⟨0, by omega⟩]]
  exact integrable_sq_optTradeHet_of_areCompatible hK hγc
    (areCompatible_const_of_isAdmissible hK hγc hP) hMon ⟨0, by omega⟩

private lemma integrable_dealerPayoffOli_aux {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    Integrable (fun y ↦
      let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩
      (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y) volume := by
  let Pf : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
  let k0 : Fin K := ⟨0, by omega⟩
  have hP0_eq : Pf k0 = P1 := by simp [Pf, k0]
  obtain ⟨_, hg2_int⟩ := integrable_gf hG hf_pos hf_cont hf_int hf2_int
  have hn_cont := continuous_optTradeHet hK hγc hcomp k0
  have hn_sq := integrable_sq_optTradeHet_aux hK hγc hcomp hf_pos hf_cont hf_int hf2_int k0
  have hP1_cont : IsAdmissible K γc P1 := hP0_eq ▸ (areCompatible_iff.mp hcomp).1 k0
  have hcont_int : Continuous (fun y ↦
      (P1 (optTradeHet K γc Pf y k0) - g y * optTradeHet K γc Pf y k0 -
        (γd / 2) * optTradeHet K γc Pf y k0 ^ 2) * f y) :=
    (((hP1_cont.isPriceSchedule.continuous.comp hn_cont).sub
      ((assG_iff.mp hG).1.continuous.mul hn_cont)).sub
      (continuous_const.mul (hn_cont.pow 2))).mul hf_cont
  obtain ⟨hlow, C_up, hup⟩ := lem_oli_estimate_general hK hγc hcomp k0
  let c0 := max |limUnder (𝓝[<] 0) (deriv P1)| |limUnder (𝓝[>] 0) (deriv P1)|
  have hc0 : 0 ≤ c0 := le_trans (abs_nonneg _) (le_max_left _ _)
  let B : ℝ → ℝ := fun y ↦
    (1 / (2 * γc)) * (y ^ 2 * f y) + (|C_up| + c0 ^ 2 / 2) * f y +
      (1 / 2) * (g y ^ 2 * f y) + (1 + |γd| / 2) * (optTradeHet K γc Pf y k0 ^ 2 * f y)
  have hB_int : Integrable B volume :=
    (((hf2_int.const_mul _).add (hf_int.const_mul _)).add (hg2_int.const_mul _)).add
      (hn_sq.const_mul _)
  refine hB_int.mono' hcont_int.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hP0_if : (if (k0 : ℕ) = 0 then P1 else Pstar) = P1 := by simp [k0]
  set n := optTradeHet K γc Pf y k0
  have hlow_y : -c0 * |n| ≤ P1 n := by have h := (hlow y).2.2; rw [hP0_if] at h; exact h
  have hup_y : P1 n ≤ y ^ 2 / (2 * γc) + C_up := by have h := hup y; rw [hP0_if] at h; exact h
  have hP1_abs : |P1 n| ≤ y ^ 2 / (2 * γc) + |C_up| + c0 * |n| := abs_le.mpr ⟨by
    have h1 : (0 : ℝ) ≤ y ^ 2 / (2 * γc) := by positivity
    have h2 : (0 : ℝ) ≤ |C_up| := abs_nonneg _
    linarith, by
    have h1 : (0 : ℝ) ≤ c0 * |n| := mul_nonneg hc0 (abs_nonneg _)
    linarith [le_abs_self C_up]⟩
  have hgn : |g y * n| ≤ g y ^ 2 / 2 + n ^ 2 / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|g y| - |n|), sq_abs (g y), sq_abs n]
  have hcn : c0 * |n| ≤ c0 ^ 2 / 2 + n ^ 2 / 2 := by
    nlinarith [sq_nonneg (c0 - |n|), sq_abs n]
  have hgd : |(γd / 2) * n ^ 2| = (|γd| / 2) * n ^ 2 := by
    rw [abs_mul, abs_div, abs_sq, show |(2 : ℝ)| = 2 from abs_of_pos two_pos]
  have htot : |P1 n - g y * n - (γd / 2) * n ^ 2| ≤
      (1 / (2 * γc)) * y ^ 2 + (|C_up| + c0 ^ 2 / 2) + (1 / 2) * g y ^ 2 +
        (1 + |γd| / 2) * n ^ 2 := by
    have ht := (abs_sub (P1 n - g y * n) ((γd / 2) * n ^ 2)).trans
      (add_le_add (abs_sub (P1 n) (g y * n)) hgd.le)
    have h_eq : (1 / (2 * γc)) * y ^ 2 + (|C_up| + c0 ^ 2 / 2) + (1 / 2) * g y ^ 2 +
        (1 + |γd| / 2) * n ^ 2 = y ^ 2 / (2 * γc) + |C_up| + (c0 ^ 2 / 2 + n ^ 2 / 2) +
          (g y ^ 2 / 2 + n ^ 2 / 2) + (|γd| / 2) * n ^ 2 := by ring
    linarith [hP1_abs, hgn, hcn]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le]
  exact (mul_le_mul_of_nonneg_right htot (hf_pos y).le).trans_eq (by dsimp only [B]; ring)

/-- Under `AssG g ∧ AssMon f g`, the dealer-1 payoff integrand for any compatible unilateral
profile `(P₁, P_*, ..., P_*)` is integrable on `ℝ` (`July26.tex:868`). -/
private theorem integrable_dealerPayoffOli_of_areCompatible {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    Integrable (fun y ↦
      let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩
      (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y) volume :=
  let ⟨h1, h2, h3, h4⟩ := assMon_parts hMon
  integrable_dealerPayoffOli_aux (γd := γd) hK hγc hG h1 h2 h3 h4 hcomp

private lemma dealerPayoffOli_eq_integral_aux {K : ℕ} {γc γd : ℝ}
    {f g Pstar P1 : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    dealerPayoffOli K γc γd f g Pstar P1 =
      ((∫ y, (let n1 :=
          optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩;
        (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y) : ℝ) : EReal) := by
  have hi := integrable_dealerPayoffOli_aux (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int hcomp
  have hK0 : 0 < K := by omega
  rw [dealerPayoffOli_def, payoffEReal_of_integrable (by simpa [hK0] using hi)]
  congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [hK0])

/-- Exact finite `EReal` integral value of `dealerPayoffOli` for any compatible deviation. -/
private theorem dealerPayoffOli_eq_integral_of_areCompatible {K : ℕ} {γc γd : ℝ}
    {f g Pstar P1 : ℝ → ℝ} (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    dealerPayoffOli K γc γd f g Pstar P1 =
      ((∫ y, (let n1 :=
          optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩;
        (P1 n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y) : ℝ) : EReal) :=
  let ⟨h1, h2, h3, h4⟩ := assMon_parts hMon
  dealerPayoffOli_eq_integral_aux hK hγc hG h1 h2 h3 h4 hcomp

/-- Every `K ≥ 2` admissible schedule `Pstar` has a compatible response (`P₁ = Pstar` itself)
yielding a finite oligopoly dealer payoff (`⊥ < ... < ⊤`, filling the TODO at `July26.tex:868`). -/
private theorem exists_finite_dealerPayoffOli_of_isAdmissible {K : ℕ} {γc γd : ℝ} {f g Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hP : IsAdmissible K γc Pstar) :
    ∃ P1 : ℝ → ℝ, AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) ∧
      ⊥ < dealerPayoffOli K γc γd f g Pstar P1 ∧ dealerPayoffOli K γc γd f g Pstar P1 < ⊤ := by
  have hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then Pstar else Pstar) := by
    rw [show (fun k : Fin K ↦ if k.1 = 0 then Pstar else Pstar) = fun _ ↦ Pstar from
      funext fun k ↦ by split_ifs <;> rfl]
    exact areCompatible_const_of_isAdmissible hK hγc hP
  refine ⟨Pstar, hcomp, ?_⟩
  rw [dealerPayoffOli_eq_integral_of_areCompatible hK hγc hG hMon hcomp]
  exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩

end HelpersAndLinearBounds

section LayerCakeFubiniOligopoly

/-- Inverse client-type map `y_1^{\bf P}(n) = m + γc n + γc (K - 1) (P'_*)⁻¹(m)` when
dealer 1 quotes marginal price `m` at quantity `n` (`July26.tex:874`). -/
private noncomputable def oliEffY (K : ℕ) (γc : ℝ) (Pstar : ℝ → ℝ) (n m : ℝ) : ℝ :=
  m + γc * n + γc * ((K : ℝ) - 1) * (marginalInv Pstar (m : EReal)).toReal

private theorem oliEffY_def (K : ℕ) (γc : ℝ) (Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEffY K γc Pstar n m =
      m + γc * n + γc * ((K : ℝ) - 1) * (marginalInv Pstar (m : EReal)).toReal := by rfl

@[simp]
private theorem oliEffY_apply (K : ℕ) (γc : ℝ) (Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEffY K γc Pstar n m =
      m + γc * n + γc * ((K : ℝ) - 1) * (marginalInv Pstar (m : EReal)).toReal := by rfl

/-- Left Fubini integrand `(γd n - m) F(y(n, m)) + H(y(n, m))` on `(-∞, 0)`
(`July26.tex:882-883`). -/
private noncomputable def oliEtaMinus (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) : ℝ :=
  let y := oliEffY K γc Pstar n m
  (γd * n - m) * effCDF f y + ∫ t in Set.Iic y, g t * f t

private theorem oliEtaMinus_def (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEtaMinus K γc γd f g Pstar n m =
      let y := oliEffY K γc Pstar n m
      (γd * n - m) * effCDF f y + ∫ t in Set.Iic y, g t * f t := by rfl

@[simp]
private theorem oliEtaMinus_apply (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEtaMinus K γc γd f g Pstar n m =
      (γd * n - m) * effCDF f (oliEffY K γc Pstar n m) +
        ∫ t in Set.Iic (oliEffY K γc Pstar n m), g t * f t := by rfl

/-- Right Fubini integrand `(m - γd n) \ol F(y(n, m)) - \ol H(y(n, m))` on `(0, ∞)`
(`July26.tex:884-885`). -/
private noncomputable def oliEtaPlus (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) : ℝ :=
  let y := oliEffY K γc Pstar n m
  (m - γd * n) * effSurvival f y - ∫ t in Set.Ioi y, g t * f t

private theorem oliEtaPlus_def (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEtaPlus K γc γd f g Pstar n m =
      let y := oliEffY K γc Pstar n m
      (m - γd * n) * effSurvival f y - ∫ t in Set.Ioi y, g t * f t := by rfl

@[simp]
private theorem oliEtaPlus_apply (K : ℕ) (γc γd : ℝ) (f g Pstar : ℝ → ℝ) (n m : ℝ) :
    oliEtaPlus K γc γd f g Pstar n m =
      (m - γd * n) * effSurvival f (oliEffY K γc Pstar n m) -
        ∫ t in Set.Ioi (oliEffY K γc Pstar n m), g t * f t := by rfl

private lemma deriv_P_bounds_of_isAdmissible {K : ℕ} {γc : ℝ} {P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) :
    (∀ x b : ℝ, 0 < x → x ≤ b → limUnder (𝓝[>] 0) (deriv P) ≤ deriv P x ∧ deriv P x ≤ deriv P b) ∧
      (∀ a x : ℝ, a ≤ x → x < 0 →
        deriv P a ≤ deriv P x ∧ deriv P x ≤ limUnder (𝓝[<] 0) (deriv P)) := by
  have h1 := isAdmissible_one_of_isAdmissible hK hγc hP
  have hd := deriv_strictMonoOn_of_isAdmissible hK hγc hP
  have hdr := tendsto_deriv_right_zero_of_isAdmissible_one h1
  have hdl := tendsto_deriv_left_zero_of_isAdmissible_one h1
  refine ⟨fun x b hx hxb ↦ ⟨?_, hd.monotoneOn hx.ne' (hx.trans_le hxb).ne' hxb⟩,
    fun a x hax hx ↦ ⟨hd.monotoneOn (hax.trans_lt hx).ne hx.ne hax, ?_⟩⟩
  · exact le_of_tendsto hdr (eventually_of_mem (Ioo_mem_nhdsGT hx) fun t ht ↦
      (hd ht.1.ne' hx.ne' ht.2).le)
  · exact ge_of_tendsto hdl (eventually_of_mem (Ioo_mem_nhdsLT hx) fun t ht ↦
      (hd hx.ne ht.2.ne ht.1).le)

private lemma intervalIntegral_deriv_sub_linear {K : ℕ} {γc γd : ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
    {P : ℝ → ℝ} (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) :
    IntervalIntegrable (fun x ↦ deriv P x - γd * x) volume 0 n ∧
      ∫ x in (0 : ℝ)..n, (deriv P x - γd * x) = P n - (γd / 2) * n ^ 2 := by
  have hPs := hP.isPriceSchedule
  have hFc : Continuous (fun x ↦ P x - (γd / 2) * x ^ 2) :=
    hPs.continuous.sub (continuous_const.mul (continuous_pow 2))
  have hFd : ∀ x ≠ 0, HasDerivAt (fun t ↦ P t - (γd / 2) * t ^ 2) (deriv P x - γd * x) x :=
    fun x hx ↦ (hPs.differentiableAt hx).hasDerivAt.fun_sub
      (((hasDerivAt_pow 2 x).const_mul (γd / 2)).congr_deriv (by ring))
  have hwm : Measurable (fun x ↦ deriv P x - γd * x) :=
    (measurable_deriv P).sub (measurable_const.mul measurable_id)
  have hbnds := deriv_P_bounds_of_isAdmissible hK hγc hP
  rcases lt_or_gt_of_ne hn with h | h
  · have hIoc : IntegrableOn (fun x ↦ deriv P x - γd * x) (Ioc n 0) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := |deriv P n| +
        |limUnder (𝓝[<] 0) (deriv P)| + |γd| * |n|)).mono' hwm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨h1, h2⟩ := hbnds.2 n x hx.1.le hx.2
      have ha1 : |deriv P x| ≤ |deriv P n| + |limUnder (𝓝[<] 0) (deriv P)| := abs_le.mpr
        ⟨by linarith [neg_le_abs (deriv P n), abs_nonneg (limUnder (𝓝[<] 0) (deriv P))],
         by linarith [le_abs_self (limUnder (𝓝[<] 0) (deriv P)), abs_nonneg (deriv P n)]⟩
      have ha2 : |γd * x| ≤ |γd| * |n| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by
          rw [abs_of_neg hx.2, abs_of_neg h]; linarith [hx.1]) (abs_nonneg _)
      exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (add_le_add ha1 ha2))
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hIoc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn
      (fun _ hx ↦ hFd _ hx.2.ne) hint
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero, zero_sub] at hftc
    exact ⟨hint.symm, by rw [intervalIntegral.integral_symm, hftc]; ring⟩
  · have hIoc : IntegrableOn (fun x ↦ deriv P x - γd * x) (Ioc 0 n) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := |limUnder (𝓝[>] 0) (deriv P)| +
        |deriv P n| + |γd| * |n|)).mono' hwm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      obtain ⟨h1, h2⟩ := hbnds.1 x n hx.1 hx.2
      have ha1 : |deriv P x| ≤ |limUnder (𝓝[>] 0) (deriv P)| + |deriv P n| := abs_le.mpr
        ⟨by linarith [neg_le_abs (limUnder (𝓝[>] 0) (deriv P)), abs_nonneg (deriv P n)],
         by linarith [le_abs_self (deriv P n), abs_nonneg (limUnder (𝓝[>] 0) (deriv P))]⟩
      have ha2 : |γd * x| ≤ |γd| * |n| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by
          rw [abs_of_pos hx.1, abs_of_pos h]; exact hx.2) (abs_nonneg _)
      exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (add_le_add ha1 ha2))
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hIoc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn
      (fun _ hx ↦ hFd _ hx.1.ne') hint
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hftc; exact ⟨hint, hftc⟩

private lemma integrable_fubini_oli_half {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar))
    (s c₀ : ℝ) (hs : |s| = 1) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hlen : ∀ y, a y < b y → b y - a y =
      |optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩|)
    (hbnd : ∀ y, a y < b y → ∀ x ∈ Ioo (a y) (b y),
      |deriv P1 x - γd * x| ≤
        c₀ + (1 + γc * (K : ℝ) * (exists_linear_bound_optTradeHet hK hγc hcomp).choose +
          |γd| * (exists_linear_bound_optTradeHet hK hγc hcomp).choose) * (1 + |y|)) :
    Integrable (fun p : ℝ × ℝ ↦ if a p.1 < p.2 ∧ p.2 < b p.1
      then s * ((deriv P1 p.2 - γd * p.2) - g p.1) * f p.1 else 0) (volume.prod volume) := by
  rcases assG_iff.mp hG with ⟨hg_cd, Cg, _, hCg⟩
  let Cn := (exists_linear_bound_optTradeHet hK hγc hcomp).choose
  have hCn_spec := (exists_linear_bound_optTradeHet hK hγc hcomp).choose_spec
  have hCn_pos : 0 < Cn := hCn_spec.1
  let A1 : ℝ := |c₀| + 1 + γc * (K : ℝ) * Cn + |γd| * Cn + Cg
  have hA1 : 0 ≤ A1 := by positivity
  let F : ℝ × ℝ → ℝ := fun p ↦ if a p.1 < p.2 ∧ p.2 < b p.1
    then s * ((deriv P1 p.2 - γd * p.2) - g p.1) * f p.1 else 0
  have hF_meas : Measurable F := Measurable.ite
    ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst)))
    ((measurable_const.mul ((((measurable_deriv P1).sub (measurable_const.mul measurable_id)).comp
      measurable_snd).sub (hg_cd.continuous.measurable.comp measurable_fst))).mul
      (hf_cont.measurable.comp measurable_fst)) measurable_const
  have hmaj : Integrable (fun y ↦ Cn * A1 * (1 + |y|) ^ 2 * f y) volume := by
    refine ((hf_int.add hf2_int).const_mul (2 * (Cn * A1))).mono'
      (((continuous_const.mul ((continuous_const.add continuous_abs).pow 2)).mul
        hf_cont)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCn_pos.le hA1)
      (sq_nonneg _)) (hf_pos y).le)]
    have hsq1 : (1 + |y|) ^ 2 ≤ 2 * (1 + y ^ 2) := by
      nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hCn_pos.le hA1))
      (hf_pos y).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF_meas.enorm.aemeasurable]
  refine (lintegral_mono fun y ↦ ?_).trans_lt hmaj.hasFiniteIntegral
  let Cy := A1 * (1 + |y|) * f y
  have hCy : 0 ≤ Cy := mul_nonneg (mul_nonneg hA1 (by positivity)) (hf_pos y).le
  by_cases hab : a y < b y
  · have hlen_le : b y - a y ≤ Cn * (1 + |y|) := (hlen y hab).trans_le (hCn_spec.2 y ⟨0, by omega⟩)
    calc ∫⁻ x, ‖F (y, x)‖ₑ
        ≤ ∫⁻ x, (Ioo (a y) (b y)).indicator (fun _ ↦ ENNReal.ofReal Cy) x :=
          lintegral_mono fun x ↦ by
            by_cases hx : a y < x ∧ x < b y
            · rw [Set.indicator_of_mem (mem_Ioo.mpr hx)]
              simp only [F, hx.1, hx.2, and_self, ↓reduceIte, Real.enorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (hf_pos y).le]
              refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (hf_pos y).le
              have h1 := hbnd y hab x hx
              have h2 := hCg y
              have h3 : c₀ ≤ |c₀| * (1 + |y|) := (le_abs_self c₀).trans (le_mul_of_one_le_right
                (abs_nonneg _) (by linarith [abs_nonneg y]))
              have h4 : c₀ + (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|) +
                  Cg * (1 + |y|) ≤ A1 * (1 + |y|) := by dsimp [A1]; linarith
              linarith
            · rw [Set.indicator_of_notMem (mem_Ioo.not.mpr hx)]; simp [F, hx]
      _ ≤ ‖Cn * A1 * (1 + |y|) ^ 2 * f y‖ₑ := by
          rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
            ← ENNReal.ofReal_mul hCy, Real.enorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (by positivity) (hf_pos y).le)]
          exact ENNReal.ofReal_le_ofReal (by
            calc Cy * (b y - a y) ≤ Cy * (Cn * (1 + |y|)) :=
                  mul_le_mul_of_nonneg_left hlen_le hCy
              _ = Cn * A1 * (1 + |y|) ^ 2 * f y := by dsimp [Cy]; ring)
  · rw [show (fun x ↦ ‖F (y, x)‖ₑ) = fun _ ↦ 0 from funext fun x ↦ by
      simp only [F, show ¬(a y < x ∧ x < b y) from fun h ↦ hab (h.1.trans h.2), ↓reduceIte,
        enorm_zero], lintegral_zero]; exact bot_le

private lemma dealerPayoffOli_eq_fubini_aux {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hAdm_star : IsAdmissible K γc Pstar) (hAdm_1 : IsAdmissible K γc P1)
    (hL : leftSlopeLim P1 = leftSlopeLim Pstar) (hR : rightSlopeLim P1 = rightSlopeLim Pstar) :
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    AreCompatible K γc P ∧
      IntegrableOn (fun n ↦ oliEtaMinus K γc γd f g Pstar n (deriv P1 n)) (Set.Iio 0) volume ∧
      IntegrableOn (fun n ↦ oliEtaPlus K γc γd f g Pstar n (deriv P1 n)) (Set.Ioi 0) volume ∧
      dealerPayoffOli K γc γd f g Pstar P1 =
        (((∫ n in Set.Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv P1 n)) +
          (∫ n in Set.Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv P1 n)) : ℝ) : EReal) := by
  let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
  let k0 : Fin K := ⟨0, by omega⟩
  have hP_adm : ∀ k : Fin K, IsAdmissible K γc (P k) := fun k ↦ by
    dsimp [P]; split_ifs <;> [exact hAdm_1; exact hAdm_star]
  have hL_eq : compatLeftLim P = leftSlopeLim Pstar := by
    have : Nonempty (Fin K) := ⟨k0⟩
    rw [compatLeftLim_def]
    refine le_antisymm (iSup_le fun k ↦ by dsimp [P]; split_ifs <;> [rw [hL]; rfl]) ?_
    calc leftSlopeLim Pstar = leftSlopeLim (P k0) := by simp [P, k0, hL]
      _ ≤ ⨆ k : Fin K, leftSlopeLim (P k) := le_iSup (leftSlopeLim ∘ P) k0
  have hR_eq : compatRightLim P = rightSlopeLim Pstar := by
    rw [compatRightLim_def]
    refine le_antisymm ?_ (le_iInf fun k ↦ by dsimp [P]; split_ifs <;> [rw [hR]; rfl])
    calc ⨅ k : Fin K, rightSlopeLim (P k) ≤ rightSlopeLim (P k0) :=
          iInf_le (rightSlopeLim ∘ P) k0
      _ = rightSlopeLim Pstar := by simp [P, k0, hR]
  have hcomp : AreCompatible K γc P := by
    refine (areCompatible_iff_slopeLims hK hγc hP_adm).mpr ?_
    rw [hL_eq, hR_eq]
    exact (leftSlopeLim_lt_leftZeroDeriv hK hγc hAdm_star).trans_le
      ((EReal.coe_le_coe_iff.mpr (leftZeroDeriv_le_rightZeroDeriv hK hγc hAdm_star)).trans
        (rightZeroDeriv_lt_rightSlopeLim hK hγc hAdm_star).le)
  let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y k0
  let yOfN : ℝ → ℝ := fun n ↦ oliEffY K γc Pstar n (deriv P1 n)
  let w : ℝ → ℝ := fun x ↦ deriv P1 x - γd * x
  have hn_meas : Measurable nOfY := (continuous_optTradeHet hK hγc hcomp k0).measurable
  obtain ⟨hgf_int, _⟩ := integrable_gf hG hf_pos hf_cont hf_int hf2_int
  have hCn_spec := (exists_linear_bound_optTradeHet hK hγc hcomp).choose_spec
  let Cn := (exists_linear_bound_optTradeHet hK hγc hcomp).choose
  have hbnds := deriv_P_bounds_of_isAdmissible hK hγc hAdm_1
  have hd_bnd (y : ℝ) (hy : nOfY y ≠ 0) :
      |deriv P1 (nOfY y)| ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := by
    have h0 := optTradeHet_foc hK hγc hcomp (y := y) (k := k0) hy
    have hP0 : P k0 = P1 := by simp [P, k0]
    have hfoc : deriv P1 (nOfY y) = y - γc * ∑ j : Fin K, optTradeHet K γc P y j := by
      rw [hP0] at h0; linarith
    rw [hfoc]
    have hs : |∑ j : Fin K, optTradeHet K γc P y j| ≤ (K : ℝ) * (Cn * (1 + |y|)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
        show |optTradeHet K γc P y j| ≤ Cn * (1 + |y|) from hCn_spec.2 y j).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    calc |y - γc * ∑ j, optTradeHet K γc P y j|
        ≤ |y| + γc * |∑ j, optTradeHet K γc P y j| := by
          simpa [abs_mul, abs_of_pos hγc] using abs_sub y (γc * ∑ j, optTradeHet K γc P y j)
      _ ≤ |y| + γc * ((K : ℝ) * (Cn * (1 + |y|))) := by
          linarith [mul_le_mul_of_nonneg_left hs hγc.le]
      _ ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := by nlinarith [abs_nonneg y]
  have hF_pos : Integrable (fun p : ℝ × ℝ ↦ if 0 < p.2 ∧ p.2 < nOfY p.1
      then (w p.2 - g p.1) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_oli_half (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int
      hcomp 1 |limUnder (𝓝[>] 0) (deriv P1)| abs_one measurable_const hn_meas
      (fun y hy ↦ by rw [sub_zero, abs_of_pos hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨y, x⟩ ↦ by dsimp only [w]; simp only [one_mul])
    change |deriv P1 x - γd * x| ≤ |limUnder (𝓝[>] 0) (deriv P1)| +
      (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|)
    obtain ⟨h1, h2⟩ := hbnds.1 x (nOfY y) hx.1 hx.2.le
    have hd := hd_bnd y hy.ne'
    have hM_nn : 0 ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) :=
      mul_nonneg (by have := hCn_spec.1; positivity) (by positivity)
    have hdx_bnd : |deriv P1 x| ≤ |limUnder (𝓝[>] 0) (deriv P1)| +
        (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := abs_le.mpr
      ⟨by linarith [neg_le_abs (limUnder (𝓝[>] 0) (deriv P1)), (abs_le.mp hd).1, hM_nn],
       by linarith [(abs_le.mp hd).2, abs_nonneg (limUnder (𝓝[>] 0) (deriv P1)), hM_nn]⟩
    have hxg : |γd * x| ≤ |γd| * Cn * (1 + |y|) := by
      rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_pos hx.1]
      exact hx.2.le.trans ((le_abs_self _).trans
        (show |nOfY y| ≤ Cn * (1 + |y|) from hCn_spec.2 y k0))
    exact (abs_sub _ _).trans (by linarith)
  have hF_neg : Integrable (fun p : ℝ × ℝ ↦ if nOfY p.1 < p.2 ∧ p.2 < 0
      then (g p.1 - w p.2) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_oli_half (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int
      hcomp (-1) |limUnder (𝓝[<] 0) (deriv P1)| (by simp) hn_meas measurable_const
      (fun y hy ↦ by rw [zero_sub, abs_of_neg hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨y, x⟩ ↦ by dsimp only [w]; split_ifs <;> ring)
    change |deriv P1 x - γd * x| ≤ |limUnder (𝓝[<] 0) (deriv P1)| +
      (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|)
    obtain ⟨h1, h2⟩ := hbnds.2 (nOfY y) x hx.1.le hx.2
    have hd := hd_bnd y hy.ne
    have hM_nn : 0 ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) :=
      mul_nonneg (by have := hCn_spec.1; positivity) (by positivity)
    have hdx_bnd : |deriv P1 x| ≤ |limUnder (𝓝[<] 0) (deriv P1)| +
        (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := abs_le.mpr
      ⟨by linarith [(abs_le.mp hd).1, abs_nonneg (limUnder (𝓝[<] 0) (deriv P1)), hM_nn],
       by linarith [le_abs_self (limUnder (𝓝[<] 0) (deriv P1)), (abs_le.mp hd).2, hM_nn]⟩
    have hxg : |γd * x| ≤ |γd| * Cn * (1 + |y|) := by
      rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_neg hx.2]
      have : -nOfY y ≤ Cn * (1 + |y|) := (neg_le_abs _).trans (hCn_spec.2 y k0)
      linarith [hx.1]
    exact (abs_sub _ _).trans (by linarith)
  have hcan (n : ℝ) (hn : n ≠ 0) : nOfY (yOfN n) = n := by
    have hP0 : P k0 = P1 := by simp [P, k0]
    have him : n ∈ {x : ℝ | x ≠ 0 ∧ compatLeftLim P < ((deriv (P k0) x : ℝ) : EReal) ∧
        ((deriv (P k0) x : ℝ) : EReal) < compatRightLim P} := by
      rw [hP0]; refine ⟨hn, ?_, ?_⟩
      · rw [hL_eq, ← hL]; exact leftSlopeLim_lt_deriv hK hγc hAdm_1 hn
      · rw [hR_eq, ← hR]; exact deriv_lt_rightSlopeLim hK hγc hAdm_1 hn
    rw [← image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
    rcases him with ⟨y, hy_ne, hy_eq⟩
    have hfoc := optTradeHet_foc_erase hK hγc hcomp (y := y) (k := k0) hy_ne
    have hsum : ∑ j ∈ Finset.univ.erase k0,
        (marginalInv (P j) ((deriv P1 n : ℝ) : EReal)).toReal =
        ((K : ℝ) - 1) * (marginalInv Pstar ((deriv P1 n : ℝ) : EReal)).toReal := by
      have hcon : ∀ j ∈ Finset.univ.erase k0, P j = Pstar := fun j hj ↦ by
        have hne : j ≠ k0 := Finset.ne_of_mem_erase hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [P, hj0]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcon j hj]]
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
        Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    dsimp only at hy_eq; rw [hP0, hy_eq, hsum] at hfoc
    have hy_val : y = yOfN n := by dsimp [yOfN, oliEffY]; rw [hfoc]; ring
    exact hy_val ▸ hy_eq
  have h_eq_pos (y x : ℝ) (hx : 0 < x) : x < nOfY y ↔ x ∈ Set.Ioi 0 ∧ yOfN x < y := by
    refine ⟨fun h ↦ ⟨hx, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · by_contra! hle
      linarith [(monotone_optTradeHet hK hγc hcomp k0 hle).trans_eq (hcan x hx.ne')]
    · have hy_pos : 0 < nOfY y := hx.trans_le ((hcan x hx.ne').symm.trans_le
        (monotone_optTradeHet hK hγc hcomp k0 h.le))
      have hlt : nOfY (yOfN x) < nOfY y := strictMonoOn_optTradeHet_tradeSet hK hγc hcomp k0
        (by change nOfY (yOfN x) ≠ 0; rw [hcan x hx.ne']; exact hx.ne') hy_pos.ne' h
      rwa [hcan x hx.ne'] at hlt
  have h_eq_neg (y x : ℝ) (hx : x < 0) : nOfY y < x ↔ x ∈ Set.Iio 0 ∧ y < yOfN x := by
    refine ⟨fun h ↦ ⟨hx, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
    · by_contra! hle
      linarith [(hcan x hx.ne).symm.trans_le (monotone_optTradeHet hK hγc hcomp k0 hle)]
    · have hy_neg : nOfY y < 0 := ((monotone_optTradeHet hK hγc hcomp k0 h.le).trans_eq
        (hcan x hx.ne)).trans_lt hx
      have hlt : nOfY y < nOfY (yOfN x) := strictMonoOn_optTradeHet_tradeSet hK hγc hcomp k0
        hy_neg.ne (by change nOfY (yOfN x) ≠ 0; rw [hcan x hx.ne]; exact hx.ne) h
      rwa [hcan x hx.ne] at hlt
  have hrhs_pos (x : ℝ) : ((w x * ∫ y in Ioi (yOfN x), f y) - ∫ y in Ioi (yOfN x), g y * f y) =
      oliEtaPlus K γc γd f g Pstar x (deriv P1 x) := by rw [oliEtaPlus_apply, ← effSurvival_def]
  have hrhs_neg (x : ℝ) : (-(w x * ∫ y in Iic (yOfN x), f y) + ∫ y in Iic (yOfN x), g y * f y) =
      oliEtaMinus K γc γd f g Pstar x (deriv P1 x) := by
    rw [oliEtaMinus_apply, ← effCDF_def]; dsimp only [w, yOfN]; ring
  have hint_pos : IntegrableOn (fun n ↦ oliEtaPlus K γc γd f g Pstar n (deriv P1 n))
      (Ioi 0) volume := by
    refine hF_pos.integral_prod_right.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (fun y ↦ if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
        (Ioi (yOfN x)).indicator (fun y ↦ w x * f y - g y * f y) from funext fun y ↦ by
      by_cases hy : yOfN x < y
      · simp only [Set.indicator_of_mem (mem_Ioi.mpr hy), mem_Ioi.mp hx,
          (h_eq_pos y x hx).mpr ⟨hx, hy⟩, and_self, ↓reduceIte]; ring
      · simp only [Set.indicator_of_notMem (mem_Ioi.not.mpr hy),
          show ¬(0 < x ∧ x < nOfY y) from fun h ↦ hy ((h_eq_pos y x hx).mp h.2).2, ↓reduceIte]]
    rw [MeasureTheory.integral_indicator measurableSet_Ioi, integral_sub
      (hf_int.integrableOn.const_mul (w x)) hgf_int.integrableOn,
      MeasureTheory.integral_const_mul, hrhs_pos]
  have hint_neg : IntegrableOn (fun n ↦ oliEtaMinus K γc γd f g Pstar n (deriv P1 n))
      (Iio 0) volume := by
    refine hF_neg.integral_prod_right.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Iio
    dsimp only
    rw [show (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
        (Iio (yOfN x)).indicator (fun y ↦ g y * f y - w x * f y) from funext fun y ↦ by
      by_cases hy : y < yOfN x
      · simp only [Set.indicator_of_mem (mem_Iio.mpr hy), mem_Iio.mp hx,
          (h_eq_neg y x hx).mpr ⟨hx, hy⟩, and_self, ↓reduceIte]; ring
      · simp only [Set.indicator_of_notMem (mem_Iio.not.mpr hy),
          show ¬(nOfY y < x ∧ x < 0) from fun h ↦ hy ((h_eq_neg y x hx).mp h.1).2, ↓reduceIte]]
    rw [MeasureTheory.integral_indicator measurableSet_Iio,
      setIntegral_congr_set Iio_ae_eq_Iic, integral_sub hgf_int.integrableOn
        (hf_int.integrableOn.const_mul (w x)), MeasureTheory.integral_const_mul, sub_eq_neg_add,
      hrhs_neg]
  refine ⟨hcomp, hint_neg, hint_pos, ?_⟩
  rw [dealerPayoffOli_eq_integral_aux hK hγc hG hf_pos hf_cont hf_int hf2_int hcomp]; congr 1
  let φ : ℝ → ℝ := fun y ↦ (P1 (nOfY y) - g y * nOfY y - (γd / 2) * nOfY y ^ 2) * f y
  have hφ_int : Integrable φ volume := integrable_dealerPayoffOli_aux (γd := γd) hK hγc hG hf_pos
    hf_cont hf_int hf2_int hcomp
  have hm1 : MeasurableSet {y : ℝ | nOfY y < 0} := measurableSet_lt hn_meas measurable_const
  have hm2 : MeasurableSet {y : ℝ | 0 < nOfY y} := measurableSet_lt measurable_const hn_meas
  have hm0 : MeasurableSet {y : ℝ | nOfY y ≠ 0} :=
    (measurableSet_eq_fun hn_meas (measurable_const (a := (0 : ℝ)))).compl
  have hzero : ∫ y in {y : ℝ | nOfY y ≠ 0}ᶜ, φ y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      have h0 : nOfY y = 0 := by simpa using hy
      simp [φ, h0, hAdm_1.isPriceSchedule.map_zero]
  have hsplit : ∫ y, φ y =
      (∫ y in {y : ℝ | nOfY y < 0}, φ y) + (∫ y in {y : ℝ | 0 < nOfY y}, φ y) := by
    have hdisj : Disjoint {y : ℝ | nOfY y < 0} {y : ℝ | 0 < nOfY y} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (show nOfY _ < 0 from h1).not_gt h2
    rw [← integral_add_compl hm0 hφ_int, hzero, add_zero,
      show {y : ℝ | nOfY y ≠ 0} = {y : ℝ | nOfY y < 0} ∪ {y : ℝ | 0 < nOfY y} from
        Set.ext fun _ ↦ ne_iff_lt_or_gt,
      setIntegral_union hdisj hm2 hφ_int.integrableOn hφ_int.integrableOn]
  have hfub_pos := setIntegral_fubini_pos_eq hF_pos hn_meas measurableSet_Ioi (fun _ h ↦ h)
    h_eq_pos (fun y hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
      (intervalIntegral_deriv_sub_linear hK hγc hAdm_1 hy.ne').1) hf_int hgf_int
  have hfub_neg := setIntegral_fubini_neg_eq hF_neg hn_meas measurableSet_Iio (fun _ h ↦ h)
    h_eq_neg (fun y hy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
      (intervalIntegral_deriv_sub_linear hK hγc hAdm_1 hy.ne).1.symm) hf_int hgf_int
  rw [hsplit, (setIntegral_congr_fun hm1 fun y hy ↦ by
      rw [intervalIntegral.integral_symm, (intervalIntegral_deriv_sub_linear hK hγc hAdm_1 hy.ne).2]
      dsimp only [φ]; ring).trans (hfub_neg.trans (setIntegral_congr_fun measurableSet_Iio
        fun n _ ↦ hrhs_neg n)), (setIntegral_congr_fun hm2 fun y hy ↦ by
      rw [(intervalIntegral_deriv_sub_linear hK hγc hAdm_1 hy.ne').2]; dsimp only [φ]; ring).trans
      (hfub_pos.trans (setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ hrhs_pos n))]

/-- **Layer-cake Fubini representation for `dealerPayoffOli`**: when `P₁` is admissible for
`K ≥ 2` and matches the limiting slopes of `P_*`, `dealerPayoffOli K γc γd f g P_* P₁` equals
`∫_{-∞}^0 oliEtaMinus + ∫_0^∞ oliEtaPlus` (`July26.tex:880-885`). -/
private theorem dealerPayoffOli_eq_fubini {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hAdm_star : IsAdmissible K γc Pstar) (hAdm_1 : IsAdmissible K γc P1)
    (hL : leftSlopeLim P1 = leftSlopeLim Pstar) (hR : rightSlopeLim P1 = rightSlopeLim Pstar) :
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    AreCompatible K γc P ∧
      IntegrableOn (fun n ↦ oliEtaMinus K γc γd f g Pstar n (deriv P1 n)) (Set.Iio 0) volume ∧
      IntegrableOn (fun n ↦ oliEtaPlus K γc γd f g Pstar n (deriv P1 n)) (Set.Ioi 0) volume ∧
      dealerPayoffOli K γc γd f g Pstar P1 =
        (((∫ n in Set.Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv P1 n)) +
          (∫ n in Set.Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv P1 n)) : ℝ) : EReal) :=
  let ⟨h1, h2, h3, h4⟩ := assMon_parts hMon
  dealerPayoffOli_eq_fubini_aux (γd := γd) hK hγc hG h1 h2 h3 h4 hAdm_star hAdm_1 hL hR

end LayerCakeFubiniOligopoly

/-- Repaired Assumption `\label{ass:f:oli}` (`Ass 2.18`): includes the missing minus sign on
`(-\ol F/f)'` on `[P'_*(0+), ∞)`. -/
private def AssFOli (γc γd : ℝ) (f g pStar : ℝ → ℝ) : Prop :=
  let p0Minus := Filter.limUnder (𝓝[<] 0) pStar
  let p0Plus := Filter.limUnder (𝓝[>] 0) pStar
  (∀ y ≤ p0Minus, deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ γd / γc) ∧
    (∀ y ≥ p0Plus, deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ γd / γc)

private theorem assFOli_def (γc γd : ℝ) (f g pStar : ℝ → ℝ) :
    AssFOli γc γd f g pStar =
      (let p0Minus := Filter.limUnder (𝓝[<] 0) pStar
      let p0Plus := Filter.limUnder (𝓝[>] 0) pStar
      (∀ y ≤ p0Minus, deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ γd / γc) ∧
        (∀ y ≥ p0Plus, deriv (fun u ↦ -(effSurvival f u / f u)) y - deriv g y ≤ γd / γc)) := by
  rfl

private def ODEBarrierHypotheses (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (δ Cg Cf : ℝ) : Prop :=
  2 ≤ K ∧ 0 < γc ∧ 0 ≤ γd ∧ 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧
    Cg ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
    (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
    (∀ y : ℝ, 1 - deriv g y < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) ∧
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    (∀ y ≤ z0, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
      1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
    (∀ y ≥ z0, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
      1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf)

private theorem odeBarrierHypotheses_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (δ Cg Cf : ℝ) :
    ODEBarrierHypotheses K γc γd f g δ Cg Cf =
      (2 ≤ K ∧ 0 < γc ∧ 0 ≤ γd ∧ 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
        ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧
        Cg ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
        (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
        (∀ y : ℝ, 1 - deriv g y < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) ∧
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        (∀ y ≤ z0, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
          1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
        (∀ y ≥ z0, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
          1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf)) := by rfl

private theorem odeBarrierHypotheses_iff {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ} :
    ODEBarrierHypotheses K γc γd f g δ Cg Cf ↔
      2 ≤ K ∧ 0 < γc ∧ 0 ≤ γd ∧ 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
        ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧
        Cg ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
        (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
        (∀ y : ℝ, 1 - deriv g y < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) ∧
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        (∀ y ≤ z0, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
          1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
        (∀ y ≥ z0, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
          1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf) := by
  rw [odeBarrierHypotheses_def]

/-- Lower barrier `v(n)` on `(-∞, 0]` (`\label{eq:pf:thm:ODE:v}`, `July26.tex:1013`). -/
private noncomputable def odeLowerMinus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) : ℝ :=
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  Function.invFunOn (fun u : ℝ ↦ effCDF f u / f u + u - g u) (Set.Iic z0)
    ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

private theorem odeLowerMinus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) :
    odeLowerMinus K γc γd f g n =
      let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
      Function.invFunOn (fun u : ℝ ↦ effCDF f u / f u + u - g u) (Set.Iic z0)
        ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- Upper barrier `w(n)` on `(-∞, 0]` (`\label{eq:pf:thm:ODE:w}`, `July26.tex:1014`). -/
private noncomputable def odeUpperMinus (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) : ℝ :=
  Function.invFun (fun u : ℝ ↦ u - g u) ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

private theorem odeUpperMinus_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) :
    odeUpperMinus K γc γd g n = Function.invFun (fun u : ℝ ↦ u - g u)
      ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- Lower barrier `w_+(n)` on `[0, ∞)` where `A(n, w_+(n)) = 0`. -/
private noncomputable def odeLowerPlus (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) : ℝ :=
  Function.invFun (fun u : ℝ ↦ u - g u) ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

private theorem odeLowerPlus_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) :
    odeLowerPlus K γc γd g n = Function.invFun (fun u : ℝ ↦ u - g u)
      ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- Upper barrier `v_+(n)` on `[0, ∞)` where `B_+(n, v_+(n)) = 0`. -/
private noncomputable def odeUpperPlus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) : ℝ :=
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  Function.invFunOn (fun u : ℝ ↦ -(effSurvival f u / f u) + u - g u) (Set.Ici z0)
    ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

private theorem odeUpperPlus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) :
    odeUpperPlus K γc γd f g n =
      let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
      Function.invFunOn (fun u : ℝ ↦ -(effSurvival f u / f u) + u - g u) (Set.Ici z0)
        ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- First quadratic barrier parameter inequality (`July26.tex:953`). -/
private def odeLowerEpsCond (K : ℕ) (γc γd δ Cf εv : ℝ) : Prop :=
  (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
    ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) ≤ 0

private theorem odeLowerEpsCond_def (K : ℕ) (γc γd δ Cf εv : ℝ) :
    odeLowerEpsCond K γc γd δ Cf εv =
      ((γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) ≤ 0) := by rfl

private theorem odeLowerEpsCond_iff {K : ℕ} {γc γd δ Cf εv : ℝ} :
    odeLowerEpsCond K γc γd δ Cf εv ↔
      (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) ≤ 0 := by rw [odeLowerEpsCond_def]

/-- Second quadratic barrier parameter inequality (`July26.tex:954`). -/
private def odeUpperEpsCond (K : ℕ) (γc γd δ Cg Cf εw : ℝ) : Prop :=
  (1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
    ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) ≥ 0

private theorem odeUpperEpsCond_def (K : ℕ) (γc γd δ Cg Cf εw : ℝ) :
    odeUpperEpsCond K γc γd δ Cg Cf εw =
      ((1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) ≥ 0) := by rfl

private theorem odeUpperEpsCond_iff {K : ℕ} {γc γd δ Cg Cf εw : ℝ} :
    odeUpperEpsCond K γc γd δ Cg Cf εw ↔
      (1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) ≥ 0 := by rw [odeUpperEpsCond_def]



private lemma mvt_on_Icc_lower {p : ℝ → ℝ} {a b c : ℝ} {s : Set ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ s) (hcd : ContDiffOn ℝ 1 p s) (hge : ∀ x ∈ s, c ≤ deriv p x) :
    c * (b - a) ≤ p b - p a := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope p hlt (hcd.mono hsub).continuousOn
    (((hcd.mono hsub).differentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
  rw [(div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm]
  exact mul_le_mul_of_nonneg_right (hge ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)) (sub_nonneg.mpr hab)

private lemma mvt_lower_bound {ψ : ℝ → ℝ} {a b l : ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hab : a ≤ b) (hbnd : ∀ y ∈ Set.Icc a b, l ≤ deriv ψ y) : l * (b - a) ≤ ψ b - ψ a :=
  mvt_on_Icc_lower hab Subset.rfl hψ_cd.contDiffOn hbnd

private lemma mvt_interval_bounds {ψ : ℝ → ℝ} {a b l u : ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hab : a ≤ b) (hbnd : ∀ y ∈ Set.Icc a b, l ≤ deriv ψ y ∧ deriv ψ y ≤ u) :
    l * (b - a) ≤ ψ b - ψ a ∧ ψ b - ψ a ≤ u * (b - a) :=
  ⟨mvt_lower_bound hψ_cd hab fun y hy ↦ (hbnd y hy).1, by
    have hneg := mvt_lower_bound hψ_cd.neg hab fun y hy ↦ by
      rw [(hψ_cd.differentiable one_ne_zero y).hasDerivAt.fun_neg.deriv]
      exact neg_le_neg (hbnd y hy).2
    linarith⟩

private lemma contDiff_neg_comp_neg {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun u : ℝ ↦ -φ (-u)) := (hφ.comp contDiff_neg).neg

private lemma deriv_neg_comp_neg {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (u : ℝ) :
    deriv (fun t ↦ -φ (-t)) u = deriv φ (-u) := by
  have h1 : HasDerivAt (fun t ↦ -φ (-t)) (-(deriv φ (-u) * -1)) u :=
    ((hφ.differentiable one_ne_zero (-u)).hasDerivAt.comp u (hasDerivAt_id u).neg).fun_neg
  rw [h1.deriv]; ring

private lemma integrable_eff_props {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) :
    (∀ x : ℝ, 0 < effCDF f x) ∧ (∀ x : ℝ, 0 < effSurvival f x) ∧
      (∀ x : ℝ, effCDF f x + effSurvival f x = ∫ y, f y) ∧
      (∀ x : ℝ, HasDerivAt (effCDF f) (f x) x) ∧ (∀ x : ℝ, HasDerivAt (effSurvival f) (-f x) x) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ y, f y := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hF_deriv (x : ℝ) : HasDerivAt (effCDF f) (f x) x := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ y in (0 : ℝ)..t, f y := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt).const_add _
  have hFb_deriv (x : ℝ) : HasDerivAt (effSurvival f) (-f x) x :=
    (show effSurvival f = fun t ↦ (∫ y, f y) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hF_deriv x).const_sub _
  have hcd_mk {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
      ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    (funext fun x ↦ (hd x).deriv).symm ▸ hc⟩
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hsum, hF_deriv, hFb_deriv, hcd_mk hF_deriv hf_cont, hcd_mk hFb_deriv hf_cont.neg⟩

private lemma barrier_phi_derivs {f g : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g)
    (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) ∧
      ContDiff ℝ 1 (fun u : ℝ ↦ u - g u) ∧
      (∀ y, deriv (fun u : ℝ ↦ u - g u) y = 1 - deriv g y) ∧
      ContDiff ℝ 1 (fun u ↦ effCDF f u / f u + u - g u) ∧
      (∀ y, deriv (fun u ↦ effCDF f u / f u + u - g u) y =
        1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y) ∧
      ContDiff ℝ 1 (fun u ↦ -(effSurvival f u / f u) + u - g u) ∧
      (∀ y, deriv (fun u ↦ -(effSurvival f u / f u) + u - g u) y =
        1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y) := by
  obtain ⟨hFp, hFbp, _, hFd, hFbd, hFc, hFbc⟩ := integrable_eff_props hf_cd hf_pos hf_int
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  refine ⟨hFp, hFbp, hFc, hFbc, contDiff_id.sub hg_cd, fun y ↦
    ((hasDerivAt_id' y).fun_sub (hgd y).hasDerivAt).deriv,
    ((hFc.div hf_cd fun u ↦ (hf_pos u).ne').add contDiff_id).sub hg_cd, fun y ↦ by
      have hq := ((hFd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
      rw [((hq.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]; ring,
    (((hFbc.div hf_cd fun u ↦ (hf_pos u).ne').neg).add contDiff_id).sub hg_cd, fun y ↦ by
      have hq := ((hFbd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
      rw [((hq.fun_neg.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]; ring⟩

private lemma deriv_pos_invFun_global {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ y : ℝ, δ ≤ deriv φ y) :
    StrictMono φ ∧ (∀ t : ℝ, ∃! y : ℝ, φ y = t) ∧
      (∀ t : ℝ, φ (Function.invFun φ t) = t) ∧ (∀ y : ℝ, Function.invFun φ (φ y) = y) ∧
      StrictMono (Function.invFun φ) ∧ Continuous (Function.invFun φ) ∧
      (∀ t : ℝ, HasDerivAt (Function.invFun φ) (deriv φ (Function.invFun φ t))⁻¹ t) := by
  have hφ_sm : StrictMono φ := strictMono_of_deriv_pos fun y ↦ hδ.trans_le (hφ_deriv y)
  have hex : ∀ t : ℝ, ∃! y : ℝ, φ y = t := fun t ↦ by
    let d := (t - φ 0) / δ
    have hlin (u v : ℝ) (huv : u ≤ v) := mvt_lower_bound hφ_cd huv fun c _ ↦ hφ_deriv c
    have hlo : φ (min 0 d) ≤ t := by
      linarith [hlin (min 0 d) 0 (min_le_left _ _), (le_div_iff₀ hδ).mp (min_le_right 0 d)]
    have hhi : t ≤ φ (max 0 d) := by
      linarith [hlin 0 (max 0 d) (le_max_left _ _), (div_le_iff₀ hδ).mp (le_max_right 0 d)]
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc ((min_le_left 0 d).trans (le_max_left 0 d))
      hφ_cd.continuous.continuousOn (⟨hlo, hhi⟩ : t ∈ Icc _ _)
    exact ⟨y, hy, fun y' hy' ↦ hφ_sm.injective (hy'.trans hy.symm)⟩
  let ψ := Function.invFun φ
  have hright : ∀ t : ℝ, φ (ψ t) = t := fun t ↦ Function.invFun_eq (hex t).exists
  have hψ_cont : Continuous ψ := continuousOn_univ.mp <| LiqProvThm311ExCore.strictMono_inv_continuousOn
    (hφ_sm.strictMonoOn univ) (fun _ _ ↦ mem_univ _) (fun t _ ↦ hright t) convex_univ
  exact ⟨hφ_sm, hex, hright, fun y ↦ hφ_sm.injective (hright (φ y)),
    fun t₁ t₂ hlt ↦ hφ_sm.lt_iff_lt.mp (by rw [hright t₁, hright t₂]; exact hlt), hψ_cont,
    fun t ↦ HasDerivAt.of_local_left_inverse hψ_cont.continuousAt (hφ_cd.differentiable
      one_ne_zero (ψ t)).hasDerivAt (hδ.trans_le (hφ_deriv (ψ t))).ne'
      (Eventually.of_forall hright)⟩

private lemma exists_root_of_deriv_pos_left {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_pos_top : ∃ R : ℝ, ∀ y ≥ R, 0 < φ y)
    (hφ_deriv : ∀ y ≤ sInf {u : ℝ | φ u = 0}, δ ≤ deriv φ y) :
    {u : ℝ | φ u = 0}.Nonempty ∧ BddBelow {u : ℝ | φ u = 0} ∧
      φ (sInf {u : ℝ | φ u = 0}) = 0 := by
  let S : Set ℝ := {u : ℝ | φ u = 0}; let r := sInf S
  have hsm : StrictMonoOn φ (Iic r) := strictMonoOn_of_deriv_pos (convex_Iic r)
    hφ_cd.continuous.continuousOn fun y hy ↦ hδ.trans_le (hφ_deriv y (mem_Iic.mp (interior_subset hy)))
  have hne : S.Nonempty := by
    by_contra hSe; rw [not_nonempty_iff_eq_empty] at hSe
    have hr0 : r = 0 := by simp [r, S, hSe]
    obtain ⟨R, hR⟩ := hφ_pos_top; let d := (-1 - φ 0) / δ
    have hbot := mvt_lower_bound hφ_cd (min_le_left 0 d) fun c hc ↦ hφ_deriv c (hc.2.trans hr0.ge)
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc ((min_le_left 0 d).trans (le_max_right R 0))
      hφ_cd.continuous.continuousOn (⟨by linarith [(le_div_iff₀ hδ).mp (min_le_right 0 d)],
        (hR (max R 0) (le_max_left _ _)).le⟩ : (0 : ℝ) ∈ Icc _ _)
    exact eq_empty_iff_forall_notMem.mp hSe u hu
  have hbdd : BddBelow S := by
    by_contra hnb; have hr0 : r = 0 := Real.sInf_of_not_bddBelow hnb
    obtain ⟨u₂, hu₂S, hu₂⟩ : ∃ u₂ ∈ S, u₂ < 0 := by by_contra! h; exact hnb ⟨0, h⟩
    obtain ⟨u₁, hu₁S, hu₁⟩ : ∃ u₁ ∈ S, u₁ < u₂ := by by_contra! h; exact hnb ⟨u₂, h⟩
    have hlt := hsm (hu₁.le.trans (hu₂.le.trans hr0.ge)) (hu₂.le.trans hr0.ge) hu₁
    change φ u₁ = 0 at hu₁S; change φ u₂ = 0 at hu₂S; linarith
  exact ⟨hne, hbdd, (isClosed_eq hφ_cd.continuous continuous_const).csInf_mem hne hbdd⟩

private lemma inv_scaled_deriv_bounds {ψ : ℝ → ℝ} {c k n d l u : ℝ} (hc : 0 ≤ c) (hl : 0 < l)
    (hd_l : l ≤ d) (hd_u : d ≤ u) (hd : HasDerivAt ψ d⁻¹ (c * n)) :
    HasDerivAt (fun t ↦ ψ (c * t) - k * t) (c / d - k) n ∧
      c / u - k ≤ c / d - k ∧ c / d - k ≤ c / l - k :=
  ⟨((hd.comp n (by simpa using (hasDerivAt_id n).const_mul c)).sub
      (by simpa using (hasDerivAt_id n).const_mul k)).congr_deriv (by rw [div_eq_mul_inv]; ring),
    by linarith [div_le_div_of_nonneg_left hc (hl.trans_le hd_l) hd_u],
    by linarith [div_le_div_of_nonneg_left hc hl hd_l]⟩

private lemma deriv_pos_invFunOn_Iic {φ : ℝ → ℝ} {δ b : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ y ≤ b, δ ≤ deriv φ y) :
    let ψ := Function.invFunOn φ (Set.Iic b)
    StrictMonoOn φ (Set.Iic b) ∧
      (∀ t < φ b, ψ t < b ∧ φ (ψ t) = t ∧ (∀ y ≤ b, φ y = t → y = ψ t) ∧
        ContinuousAt ψ t ∧ HasDerivAt ψ (deriv φ (ψ t))⁻¹ t) ∧
      (∀ y ≤ b, ψ (φ y) = y) := by
  let ψ := Function.invFunOn φ (Iic b)
  have hφ_sm : StrictMonoOn φ (Iic b) := strictMonoOn_of_deriv_pos (convex_Iic b)
    hφ_cd.continuous.continuousOn fun y hy ↦ hδ.trans_le (hφ_deriv y (mem_Iic.mp (interior_subset hy)))
  have hex : ∀ t < φ b, ∃ y ∈ Iic b, φ y = t := fun t ht ↦ by
    let a := min (b - 1) (b + (t - φ b) / δ)
    have ha_lt : a < b := min_lt_of_left_lt (by linarith)
    have hd : a - b ≤ (t - φ b) / δ := sub_le_iff_le_add'.mpr (min_le_right _ _)
    obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc ha_lt.le hφ_cd.continuous.continuousOn
      ⟨by linarith [mvt_lower_bound hφ_cd ha_lt.le fun c hc ↦ hφ_deriv c hc.2,
        (le_div_iff₀ hδ).mp hd], ht.le⟩
    exact ⟨y, hyIcc.2, hy_eq⟩
  have hlt : ∀ t < φ b, ψ t < b := fun t ht ↦ (Function.invFunOn_mem (hex t ht)).lt_of_ne
    fun heq ↦ ht.ne (by rw [← Function.invFunOn_eq (hex t ht)]; exact congrArg φ heq)
  have heq : ∀ t < φ b, φ (ψ t) = t := fun t ht ↦ Function.invFunOn_eq (hex t ht)
  have hcont : ∀ t < φ b, ContinuousAt ψ t := fun t ht ↦
    (LiqProvThm311ExCore.strictMono_inv_continuousOn hφ_sm (fun s hs ↦ (hlt s hs).le)
      heq (convex_Iic b)).continuousAt (isOpen_Iio.mem_nhds ht)
  exact ⟨hφ_sm, fun t ht ↦ ⟨hlt t ht, heq t ht, fun y hy hy_eq ↦
      hφ_sm.injOn hy (Function.invFunOn_mem (hex t ht)) (hy_eq.trans (heq t ht).symm),
    hcont t ht, HasDerivAt.of_local_left_inverse (hcont t ht)
      (hφ_cd.differentiable one_ne_zero (ψ t)).hasDerivAt
      (hδ.trans_le (hφ_deriv (ψ t) (hlt t ht).le)).ne'
      (eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ heq s hs)⟩,
    fun y hy ↦ hφ_sm.injOn (Function.invFunOn_apply_mem hy) hy (Function.invFunOn_apply_eq hy)⟩

private lemma deriv_pos_invFunOn_Ici {φ : ℝ → ℝ} {δ b : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ y ≥ b, δ ≤ deriv φ y) :
    let ψ := Function.invFunOn φ (Set.Ici b)
    StrictMonoOn φ (Set.Ici b) ∧
      (∀ t > φ b, b < ψ t ∧ φ (ψ t) = t ∧ (∀ y ≥ b, φ y = t → y = ψ t) ∧
        ContinuousAt ψ t ∧ HasDerivAt ψ (deriv φ (ψ t))⁻¹ t) := by
  let φn : ℝ → ℝ := fun u ↦ -φ (-u)
  obtain ⟨hsm_n, hprops_n, _⟩ := deriv_pos_invFunOn_Iic (b := -b) hδ
    (contDiff_neg_comp_neg hφ_cd) fun u _ ↦ (deriv_neg_comp_neg hφ_cd u).symm ▸ hφ_deriv (-u)
      (by linarith)
  have hφ_sm : StrictMonoOn φ (Ici b) := fun x hx y hy hxy ↦ by
    have h1 := hsm_n (neg_le_neg (mem_Ici.mp hy)) (neg_le_neg (mem_Ici.mp hx)) (neg_lt_neg hxy)
    simpa [φn] using h1
  let ψ := Function.invFunOn φ (Ici b); let ψn := Function.invFunOn φn (Iic (-b))
  have hnt : ∀ t > φ b, -t < φn (-b) := fun t ht ↦ by simp only [φn, neg_neg]; linarith
  have hex : ∀ t > φ b, ∃ y ∈ Ici b, φ y = t := fun t ht ↦
    let ⟨_, hn_eq, _⟩ := hprops_n (-t) (hnt t ht)
    ⟨-ψn (-t), mem_Ici.mpr (by linarith), by change -φ (-ψn (-t)) = -t at hn_eq; linarith⟩
  have heq_neg : ∀ t > φ b, ψ t = -ψn (-t) := fun t ht ↦
    let ⟨_, hn_eq, _⟩ := hprops_n (-t) (hnt t ht)
    hφ_sm.injOn (Function.invFunOn_mem (hex t ht)) (mem_Ici.mpr (by linarith)) <| by
      change -φ (-ψn (-t)) = -t at hn_eq; rw [Function.invFunOn_eq (hex t ht)]; linarith
  refine ⟨hφ_sm, fun t ht ↦ ?_⟩
  obtain ⟨_, _, _, hn_cont, hn_deriv⟩ := hprops_n (-t) (hnt t ht)
  have hev : ψ =ᶠ[𝓝 t] fun s ↦ -ψn (-s) := eventually_of_mem (Ioi_mem_nhds ht) fun _ ↦ heq_neg _
  exact ⟨by change b < ψ t; rw [heq_neg t ht]; linarith, Function.invFunOn_eq (hex t ht),
    fun y hy hy_eq ↦ hφ_sm.injOn hy (Function.invFunOn_mem (hex t ht))
      (hy_eq.trans (Function.invFunOn_eq (hex t ht)).symm),
    ((hn_cont.comp continuousAt_neg).neg).congr_of_eventuallyEq hev,
    ((hn_deriv.comp t (hasDerivAt_id t).neg).fun_neg.congr_of_eventuallyEq hev).congr_deriv
      (by rw [deriv_neg_comp_neg hφ_cd (ψn (-t)),
        show -ψn (-t) = ψ t from (heq_neg t ht).symm]; ring)⟩

/-- Basic properties, identity `A(n, w n) = 0`, and derivative bounds (`\label{eq:w prime}`)
for `odeUpperMinus` and `odeLowerPlus`. -/
private theorem odeUpperMinus_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let w := odeUpperMinus K γc γd g
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    odeLowerPlus K γc γd g = w ∧ w 0 = z0 ∧ Continuous w ∧
      (∀ n : ℝ, odeNumA K γc γd g n (w n) = 0) ∧
      (∀ n ≤ 0, w n + (K : ℝ) * γc * n ≤ z0) ∧ (∀ n ≥ 0, z0 ≤ w n + (K : ℝ) * γc * n) ∧
      (∀ n : ℝ, ∃ w' : ℝ, HasDerivAt w w' n ∧
        (γd + (K : ℝ) * γc) / Cg - (K : ℝ) * γc ≤ w' ∧
        w' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc ∧ 0 < w') := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, hγd, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, hg_lt, _⟩
  obtain ⟨_, _, _, _, hφ0_cd, hφ0_d, _⟩ := barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨_, _, hright, _, hψ_sm, hψ_cont, hψ_deriv⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  let ψ0 := Function.invFun (fun u : ℝ ↦ u - g u); let c := γd + (K : ℝ) * γc
  have hc_pos : 0 < c := by positivity
  refine ⟨rfl, by simp [odeUpperMinus_def],
    (hψ_cont.comp (continuous_const.mul continuous_id)).sub (continuous_const.mul continuous_id),
    fun n ↦ ?_,
    fun n hn ↦ by simpa [odeUpperMinus_def, ψ0] using
      hψ_sm.monotone (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hn),
    fun n hn ↦ by simpa [odeUpperMinus_def, ψ0] using hψ_sm.monotone (mul_nonneg hc_pos.le hn),
    fun n ↦ ?_⟩
  · have hr := hright (c * n); simp only [odeUpperMinus_def, odeNumA_apply] at hr ⊢
    change ψ0 (c * n) - g (ψ0 (c * n)) = c * n at hr
    rw [show ψ0 ((γd + ↑K * γc) * n) - ↑K * γc * n + ↑K * γc * n = ψ0 (c * n) by ring]
    dsimp [c] at hr; linarith
  · let y := ψ0 (c * n)
    obtain ⟨hd, h1, h2⟩ := inv_scaled_deriv_bounds (k := (K : ℝ) * γc) hc_pos.le hδ
      (hg_bnd y).1 (hg_bnd y).2 ((hψ_deriv (c * n)).congr_deriv (by rw [hφ0_d y]))
    exact ⟨_, hd, h1, h2, sub_pos.mpr <| (lt_div_iff₀ (hδ.trans_le (hg_bnd y).1)).mpr
      (by linarith [(lt_div_iff₀ (by positivity : 0 < (K : ℝ) * γc)).mp (hg_lt y)])⟩

/-- Properties, root identity `B_-(n, v n) = 0`, `v < w`, and derivative bounds
(`\label{eq:v prime}`) for `odeLowerMinus` on `(-∞, 0]`. -/
private theorem odeLowerMinus_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let v := odeLowerMinus K γc γd f g
    let w := odeUpperMinus K γc γd g
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    v 0 = yMinus ∧ ContinuousOn v (Set.Iic 0) ∧
      (∀ n ≤ 0, v n < w n ∧ v n + (K : ℝ) * γc * n < z0 ∧
        odeDenMinus K γc γd f g n (v n) = 0) ∧
      (∀ n ≤ 0, ∃ v' : ℝ, HasDerivAt v v' n ∧
        (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ v' ∧
        v' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, hγd, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  obtain ⟨hF_pos, _, _, _, hφ0_cd, hφ0_d, hφM_cd, hφM_d, _⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨hφ0_sm, _, hφ0_r, _⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  have hz0 := hφ0_r 0; let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  obtain ⟨hφM_sm, hprops, _⟩ :=
    deriv_pos_invFunOn_Iic hδ hφM_cd fun y hy ↦ (hφM_d y).symm ▸ (hfM_bnd y hy).1
  let ψM := Function.invFunOn φM (Iic z0); let c := γd + (K : ℝ) * γc
  have hc_pos : 0 < c := by positivity
  have hφM_z0 : 0 < φM z0 := by have := div_pos (hF_pos z0) (hf_pos z0); dsimp [φM]; linarith
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  have hv_eq (t : ℝ) : v t + (K : ℝ) * γc * t = ψM (c * t) := by
    simp [v, odeLowerMinus_def, ψM, φM, z0, c]
  have hcn (n : ℝ) (hn : n ≤ 0) : c * n < φM z0 :=
    (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hn).trans_lt hφM_z0
  have hv0_root : v 0 = sInf {u : ℝ | φM u = 0} := by
    obtain ⟨_, heq0, huniq0, _⟩ := hprops 0 hφM_z0
    have hset : {u : ℝ | φM u = 0} = {ψM 0} := Set.ext fun u ↦ ⟨fun hu ↦ by
      rcases le_or_gt u z0 with h | h; · exact huniq0 u h hu
      · have := hφ0_sm h; have := div_pos (hF_pos u) (hf_pos u); change φM u = 0 at hu
        dsimp [φM] at hu; linarith, fun hu ↦ hu ▸ heq0⟩
    rw [show v 0 = ψM 0 by simpa using hv_eq 0, hset, csInf_singleton]
  have hw_spec := odeUpperMinus_props hB
  refine ⟨hv0_root, fun n hn ↦ let ⟨_, _, _, hcψ, _⟩ := hprops (c * n) (hcn n hn)
    ((hcψ.comp (continuousAt_const.mul continuousAt_id)).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨hlt, heq, _⟩ := hprops (c * n) (hcn n hn)
    have hvn_lt : v n + (K : ℝ) * γc * n < z0 := hv_eq n ▸ hlt
    have heq' : φM (v n + (K : ℝ) * γc * n) = c * n := hv_eq n ▸ heq
    have hw_A := hw_spec.2.2.2.1 n; rw [odeNumA_apply] at hw_A
    refine ⟨lt_of_not_ge fun hle ↦ ?_, hvn_lt, by
      rw [odeDenMinus_def, odeNumA_apply]; dsimp [φM, c] at heq'; linarith⟩
    have := hφM_sm.monotoneOn (hw_spec.2.2.2.2.1 n hn) hvn_lt.le (by linarith)
    have := div_pos (hF_pos (w n + (K : ℝ) * γc * n)) (hf_pos (w n + (K : ℝ) * γc * n))
    dsimp [φM, c] at heq' this; linarith
  · obtain ⟨hlt, _, _, _, hdψ⟩ := hprops (c * n) (hcn n hn)
    have hy_bnd := hfM_bnd (ψM (c * n)) hlt.le; rw [← hφM_d (ψM (c * n))] at hy_bnd
    exact ⟨_, inv_scaled_deriv_bounds (k := (K : ℝ) * γc) hc_pos.le hδ hy_bnd.1 hy_bnd.2 hdψ⟩

/-- Properties, root identity `B_+(n, v_+ n) = 0`, `w_+ < v_+`, and derivative bounds for
`odeUpperPlus` on `[0, ∞)`. -/
private theorem odeUpperPlus_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let wPlus := odeLowerPlus K γc γd g
    let vPlus := odeUpperPlus K γc γd f g
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    vPlus 0 = yPlus ∧ ContinuousOn vPlus (Set.Ici 0) ∧
      (∀ n ≥ 0, wPlus n < vPlus n ∧ z0 < vPlus n + (K : ℝ) * γc * n ∧
        odeDenPlus K γc γd f g n (vPlus n) = 0) ∧
      (∀ n ≥ 0, ∃ v' : ℝ, HasDerivAt vPlus v' n ∧
        (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ v' ∧
        v' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, hγd, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  obtain ⟨_, hFb_pos, _, _, hφ0_cd, hφ0_d, _, _, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨hφ0_sm, _, hφ0_r, _⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  have hz0 := hφ0_r 0; let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  obtain ⟨hφP_sm, hprops⟩ :=
    deriv_pos_invFunOn_Ici hδ hφP_cd fun y hy ↦ (hφP_d y).symm ▸ (hfP_bnd y hy).1
  let ψP := Function.invFunOn φP (Ici z0); let c := γd + (K : ℝ) * γc
  have hc_pos : 0 < c := by positivity
  have hφP_z0 : φP z0 < 0 := by have := div_pos (hFb_pos z0) (hf_pos z0); dsimp [φP]; linarith
  let vPlus := odeUpperPlus K γc γd f g; let wPlus := odeLowerPlus K γc γd g
  have hv_eq (t : ℝ) : vPlus t + (K : ℝ) * γc * t = ψP (c * t) := by
    simp [vPlus, odeUpperPlus_def, ψP, φP, z0, c]
  have hcn (n : ℝ) (hn : 0 ≤ n) : φP z0 < c * n := hφP_z0.trans_le (mul_nonneg hc_pos.le hn)
  have hv0_root : vPlus 0 = sSup {u : ℝ | φP u = 0} := by
    obtain ⟨_, heq0, huniq0, _⟩ := hprops 0 hφP_z0
    have hset : {u : ℝ | φP u = 0} = {ψP 0} := Set.ext fun u ↦ ⟨fun hu ↦ by
      rcases le_or_gt z0 u with h | h; · exact huniq0 u h hu
      · have := hφ0_sm h; have := div_pos (hFb_pos u) (hf_pos u); change φP u = 0 at hu
        dsimp [φP] at hu; linarith, fun hu ↦ hu ▸ heq0⟩
    rw [show vPlus 0 = ψP 0 by simpa using hv_eq 0, hset, csSup_singleton]
  have hw_spec := odeUpperMinus_props hB
  refine ⟨hv0_root, fun n hn ↦ let ⟨_, _, _, hcψ, _⟩ := hprops (c * n) (hcn n hn)
    ((hcψ.comp (continuousAt_const.mul continuousAt_id)).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨hgt, heq, _⟩ := hprops (c * n) (hcn n hn)
    have hvn_gt : z0 < vPlus n + (K : ℝ) * γc * n := hv_eq n ▸ hgt
    have heq' : φP (vPlus n + (K : ℝ) * γc * n) = c * n := hv_eq n ▸ heq
    have hw_eq := hw_spec.1; have hw_z := hw_eq ▸ hw_spec.2.2.2.2.2.1 n hn
    have hw_A := hw_spec.2.2.2.1 n; rw [← hw_eq, odeNumA_apply] at hw_A
    refine ⟨lt_of_not_ge fun hle ↦ ?_, hvn_gt, by
      rw [odeDenPlus_def, odeNumA_apply]; dsimp [φP, c] at heq'; linarith⟩
    have := hφP_sm.monotoneOn hvn_gt.le hw_z (by linarith)
    have := div_pos (hFb_pos (wPlus n + (K : ℝ) * γc * n)) (hf_pos (wPlus n + (K : ℝ) * γc * n))
    dsimp [φP, c] at heq' this; linarith
  · obtain ⟨hgt, _, _, _, hdψ⟩ := hprops (c * n) (hcn n hn)
    have hy_bnd := hfP_bnd (ψP (c * n)) hgt.le; rw [← hφP_d (ψP (c * n))] at hy_bnd
    exact ⟨_, inv_scaled_deriv_bounds (k := (K : ℝ) * γc) hc_pos.le hδ hy_bnd.1 hy_bnd.2 hdψ⟩

/-- Comparison bounds on `A(n, z)` and `B_-(n, z)` for `n ≤ 0` and `v(n) ≤ z ≤ w(n)`
(`\label{eq:pf:thm:ODE:A comp}`, `\label{eq:pf:thm:ODE:B comp}`). -/
private theorem odeNumA_odeDenMinus_bounds {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {n z : ℝ} (hn : n ≤ 0)
    (hvz : odeLowerMinus K γc γd f g n ≤ z) (hzw : z ≤ odeUpperMinus K γc γd g n) :
    δ * (odeUpperMinus K γc γd g n - z) ≤ odeNumA K γc γd g n z ∧
      odeNumA K γc γd g n z ≤ Cg * (odeUpperMinus K γc γd g n - z) ∧
      δ * (z - odeLowerMinus K γc γd f g n) ≤ odeDenMinus K γc γd f g n z ∧
      odeDenMinus K γc γd f g n z ≤ Cf * (z - odeLowerMinus K γc γd f g n) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  obtain ⟨_, _, _, _, hφ0_cd, hφ0_d, hφM_cd, hφM_d, _⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  let φ0 : ℝ → ℝ := fun u ↦ u - g u; let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  let k := (K : ℝ) * γc
  have hmvt_A := mvt_interval_bounds hφ0_cd (by linarith : z + k * n ≤ w n + k * n)
    fun y _ ↦ hφ0_d y ▸ hg_bnd y
  have hA_eq : odeNumA K γc γd g n z = φ0 (w n + k * n) - φ0 (z + k * n) := by
    have hw_A := hw_s.2.2.2.1 n; rw [odeNumA_apply] at hw_A ⊢; dsimp [φ0, k] at *; linarith
  have hmvt_B := mvt_interval_bounds hφM_cd (by linarith : v n + k * n ≤ z + k * n)
    fun y hy ↦ hφM_d y ▸ hfM_bnd y (hy.2.trans (by linarith [hw_s.2.2.2.2.1 n hn]))
  have hB_eq : odeDenMinus K γc γd f g n z = φM (z + k * n) - φM (v n + k * n) := by
    have hv_B := (hv_s.2.2.1 n hn).2.2
    rw [odeDenMinus_def, odeNumA_apply] at hv_B ⊢; dsimp [φM, k] at *; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Comparison bounds on `A(n, z)` and `B_+(n, z)` for `n ≥ 0` and `w_+(n) ≤ z ≤ v_+(n)`. -/
private theorem odeNumA_odeDenPlus_bounds {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {n z : ℝ} (hn : 0 ≤ n)
    (hwz : odeLowerPlus K γc γd g n ≤ z) (hzv : z ≤ odeUpperPlus K γc γd f g n) :
    -Cg * (z - odeLowerPlus K γc γd g n) ≤ odeNumA K γc γd g n z ∧
      odeNumA K γc γd g n z ≤ -δ * (z - odeLowerPlus K γc γd g n) ∧
      -Cf * (odeUpperPlus K γc γd f g n - z) ≤ odeDenPlus K γc γd f g n z ∧
      odeDenPlus K γc γd f g n z ≤ -δ * (odeUpperPlus K γc γd f g n - z) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  obtain ⟨_, _, _, _, hφ0_cd, hφ0_d, _, _, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hv_s := odeUpperPlus_props hB
  let wPlus := odeLowerPlus K γc γd g; let vPlus := odeUpperPlus K γc γd f g
  let φ0 : ℝ → ℝ := fun u ↦ u - g u; let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  let k := (K : ℝ) * γc
  have hmvt_A := mvt_interval_bounds hφ0_cd (by linarith : wPlus n + k * n ≤ z + k * n)
    fun y _ ↦ hφ0_d y ▸ hg_bnd y
  have hw_eq := hw_s.1; have hw_z0 := hw_eq ▸ hw_s.2.2.2.2.2.1 n hn
  have hA_eq : odeNumA K γc γd g n z = -(φ0 (z + k * n) - φ0 (wPlus n + k * n)) := by
    have hw_A := hw_s.2.2.2.1 n
    rw [← hw_eq] at hw_A; rw [odeNumA_apply] at hw_A ⊢; dsimp [φ0, k] at *; linarith
  have hmvt_B := mvt_interval_bounds hφP_cd (by linarith : z + k * n ≤ vPlus n + k * n)
    fun y hy ↦ hφP_d y ▸ hfP_bnd y (hw_z0.trans (by linarith [hy.1]))
  have hB_eq : odeDenPlus K γc γd f g n z = -(φP (vPlus n + k * n) - φP (z + k * n)) := by
    have hv_B := (hv_s.2.2.1 n hn).2.2
    rw [odeDenPlus_def, odeNumA_apply] at hv_B ⊢; dsimp [φP, k] at *; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩




private lemma integrable_eff_derivs {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) :
    (∀ x : ℝ, 0 < effCDF f x) ∧ (∀ x : ℝ, 0 < effSurvival f x) ∧
      (∀ x : ℝ, HasDerivAt (effCDF f) (f x) x) ∧
      (∀ x : ℝ, HasDerivAt (effSurvival f) (-f x) x) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ y, f y := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hF_deriv (x : ℝ) : HasDerivAt (effCDF f) (f x) x := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ y in (0 : ℝ)..t, f y := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt).const_add _
  have hFb_deriv (x : ℝ) : HasDerivAt (effSurvival f) (-f x) x :=
    (show effSurvival f = fun t ↦ (∫ y, f y) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hF_deriv x).const_sub _
  have hcd_mk {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
      ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    (funext fun x ↦ (hd x).deriv).symm ▸ hc⟩
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hF_deriv, hFb_deriv, hcd_mk hF_deriv hf_cont, hcd_mk hFb_deriv hf_cont.neg⟩

private lemma deriv_nonneg_of_strictMonoOn {p : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hsm : StrictMonoOn p s) (hcd : ContDiffOn ℝ 1 p s) {n : ℝ} (hn : n ∈ s) :
    0 ≤ deriv p n := by
  have hd : HasDerivAt p (deriv p n) n :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds hn)).hasDerivAt
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono n (s := Ioi n) fun _ hx ↦ ne_of_gt hx)
  refine ge_of_tendsto hlim ?_
  filter_upwards [nhdsWithin_le_nhds (hs.mem_nhds hn), self_mem_nhdsWithin] with x hxs hxn
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hsm hn hxs hxn).le) (sub_pos.mpr hxn).le

private lemma exists_zero_limits_of_strictMonoOn {p : ℝ → ℝ} (hsm : StrictMonoOn p ({0}ᶜ)) :
    ∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧ p0M ≤ p0P := by
  let p0M := sSup (p '' Iio 0); let p0P := sInf (p '' Ioi 0)
  have hneM : (p '' Iio 0).Nonempty := ⟨p (-1), -1, by norm_num, rfl⟩
  have hneP : (p '' Ioi 0).Nonempty := ⟨p 1, 1, by norm_num, rfl⟩
  have hbddM : BddAbove (p '' Iio 0) := ⟨p 1, by
    rintro _ ⟨x, hx, rfl⟩; exact (hsm (ne_of_lt hx) one_ne_zero (hx.trans zero_lt_one)).le⟩
  have hbddP : BddBelow (p '' Ioi 0) := ⟨p (-1), by
    rintro _ ⟨x, hx, rfl⟩
    exact (hsm (by norm_num) (ne_of_gt hx) ((by norm_num : (-1 : ℝ) < 0).trans hx)).le⟩
  refine ⟨p0M, p0P, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩,
    tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, csSup_le hneM ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hax⟩ := exists_lt_of_lt_csSup hneM ha
    filter_upwards [Ioo_mem_nhdsLT hx] with t ht
    exact hax.trans (hsm (ne_of_lt hx) (ne_of_lt ht.2) ht.1)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (le_csSup hbddM ⟨t, ht, rfl⟩).trans_lt hb
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (csInf_le hbddP ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxb⟩ := exists_lt_of_csInf_lt hneP hb
    filter_upwards [Ioo_mem_nhdsGT hx] with t ht
    exact (hsm (ne_of_gt ht.1) (ne_of_gt hx) ht.2).trans hxb
  · rintro _ ⟨x, hx, rfl⟩; refine le_csInf hneP ?_
    rintro _ ⟨y, hy, rfl⟩; exact (hsm (ne_of_lt hx) (ne_of_gt hy) (hx.trans hy)).le

private lemma hasDerivAt_odeSol_minus {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : n < 0) :
    HasDerivAt p (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
      odeDenMinus K γc γd f g n (p n)) n := by
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, hM, _⟩
  rw [← (hM n hn).2]
  exact ((hcd.differentiableOn one_ne_zero).differentiableAt
    (isOpen_compl_singleton.mem_nhds hn.ne)).hasDerivAt

private lemma hasDerivAt_odeSol_plus {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : 0 < n) :
    HasDerivAt p (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) /
      odeDenPlus K γc γd f g n (p n)) n := by
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, _, hP⟩
  rw [← (hP n hn).2]
  exact ((hcd.differentiableOn one_ne_zero).differentiableAt
    (isOpen_compl_singleton.mem_nhds hn.ne')).hasDerivAt


private theorem odeSol_apriori_estimates {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hf_pos : ∀ y, 0 < f y) (hF_pos : ∀ y, 0 < effCDF f y)
    (hFb_pos : ∀ y, 0 < effSurvival f y) (hp : IsOligopolyODESol K γc γd f g p) :
    (∀ n < 0, 0 < odeDenMinus K γc γd f g n (p n) ∧ 0 ≤ odeNumA K γc γd g n (p n) ∧
        odeNumA K γc γd g n (p n) <
          effCDF f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n)) ∧
      (∀ n > 0, odeDenPlus K γc γd f g n (p n) < 0 ∧ odeNumA K γc γd g n (p n) ≤ 0 ∧
        -(effSurvival f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n)) <
          odeNumA K γc γd g n (p n)) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧ p0M ≤ p0P) := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, hM, hP⟩
  have hcK : 0 < ((K : ℝ) - 1) * γc :=
    mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, exists_zero_limits_of_strictMonoOn hsm⟩
  · have hd_nn := deriv_nonneg_of_strictMonoOn isOpen_compl_singleton hsm hcd hn.ne
    obtain ⟨hBne, heq⟩ := hM n hn
    have hAB : 0 ≤ odeNumA K γc γd g n (p n) / odeDenMinus K γc γd f g n (p n) :=
      nonneg_of_mul_nonneg_right (by rw [← mul_div_assoc, ← heq]; exact hd_nn) hcK
    have hR : 0 < effCDF f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n) :=
      div_pos (hF_pos _) (hf_pos _)
    have hB_def := odeDenMinus_def K γc γd f g n (p n)
    have hB_pos : 0 < odeDenMinus K γc γd f g n (p n) := by
      rcases lt_or_gt_of_ne hBne with hB_neg | hB_pos
      · have hA_np : odeNumA K γc γd g n (p n) ≤ 0 := by
          by_contra! hA_pos; exact absurd hAB (not_le.mpr (div_neg_of_pos_of_neg hA_pos hB_neg))
        linarith
      · exact hB_pos
    have hA_nn : 0 ≤ odeNumA K γc γd g n (p n) :=
      (div_nonneg_iff.mp hAB).elim And.left fun h ↦ absurd hB_pos (not_lt.mpr h.2)
    exact ⟨hB_pos, hA_nn, by linarith⟩
  · have hd_nn := deriv_nonneg_of_strictMonoOn isOpen_compl_singleton hsm hcd hn.ne'
    obtain ⟨hBne, heq⟩ := hP n hn
    have hAB : 0 ≤ odeNumA K γc γd g n (p n) / odeDenPlus K γc γd f g n (p n) :=
      nonneg_of_mul_nonneg_right (by rw [← mul_div_assoc, ← heq]; exact hd_nn) hcK
    have hS : 0 < effSurvival f (p n + (K : ℝ) * γc * n) / f (p n + (K : ℝ) * γc * n) :=
      div_pos (hFb_pos _) (hf_pos _)
    have hB_def := odeDenPlus_def K γc γd f g n (p n)
    have hB_neg : odeDenPlus K γc γd f g n (p n) < 0 := by
      rcases lt_or_gt_of_ne hBne with hB_neg | hB_pos
      · exact hB_neg
      · have hA_nn : 0 ≤ odeNumA K γc γd g n (p n) := by
          by_contra! hA_neg; exact absurd hAB (not_le.mpr (div_neg_of_neg_of_pos hA_neg hB_pos))
        linarith
    have hA_np : odeNumA K γc γd g n (p n) ≤ 0 :=
      (div_nonneg_iff.mp hAB).elim (fun h ↦ absurd hB_neg (not_lt.mpr h.2)) And.left
    exact ⟨hB_neg, hA_np, by linarith⟩

/-- **Limit ordering (`July26.tex:993-996`)**: any left branch satisfying `A(n, pM n) ≥ 0` on
`(-∞, 0)` and right branch satisfying `A(n, pP n) ≤ 0` on `(0, ∞)` satisfy
`lim_{n → 0-} pM n ≤ lim_{n → 0+} pP n` whenever `g` is continuous and `id - g` is strictly
increasing. -/
private theorem leftLim_le_rightLim_of_apriori_estimates {K : ℕ} {γc γd : ℝ} {g pM pP : ℝ → ℝ}
    {L₁ L₂ : ℝ} (hg_cont : Continuous g) (hsm : StrictMono (fun y : ℝ ↦ y - g y))
    (hM_est : ∀ n < 0, 0 ≤ odeNumA K γc γd g n (pM n))
    (hP_est : ∀ n > 0, odeNumA K γc γd g n (pP n) ≤ 0)
    (hL₁ : Tendsto pM (𝓝[<] 0) (𝓝 L₁)) (hL₂ : Tendsto pP (𝓝[>] 0) (𝓝 L₂)) : L₁ ≤ L₂ := by
  have h1 : Tendsto (fun n ↦ odeNumA K γc γd g n (pM n)) (𝓝[<] 0) (𝓝 (-(L₁ - g L₁))) := by
    have h0 : Tendsto (fun n : ℝ ↦ n) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun n ↦ pM n + (K : ℝ) * γc * n) (𝓝[<] 0) (𝓝 L₁) := by
      simpa only [mul_zero, add_zero] using hL₁.add (tendsto_const_nhds.mul h0)
    have ht := (((tendsto_const_nhds (x := γd)).mul h0).sub hL₁).add
      ((hg_cont.continuousAt.tendsto).comp harg)
    simpa only [odeNumA_apply, Function.comp_apply, mul_zero, zero_sub, neg_sub,
      show -L₁ + g L₁ = g L₁ - L₁ by ring] using ht
  have h2 : Tendsto (fun n ↦ odeNumA K γc γd g n (pP n)) (𝓝[>] 0) (𝓝 (-(L₂ - g L₂))) := by
    have h0 : Tendsto (fun n : ℝ ↦ n) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have harg : Tendsto (fun n ↦ pP n + (K : ℝ) * γc * n) (𝓝[>] 0) (𝓝 L₂) := by
      simpa only [mul_zero, add_zero] using hL₂.add (tendsto_const_nhds.mul h0)
    have ht := (((tendsto_const_nhds (x := γd)).mul h0).sub hL₂).add
      ((hg_cont.continuousAt.tendsto).comp harg)
    simpa only [odeNumA_apply, Function.comp_apply, mul_zero, zero_sub, neg_sub,
      show -L₂ + g L₂ = g L₂ - L₂ by ring] using ht
  have hle₁ := ge_of_tendsto h1 (Eventually.mono self_mem_nhdsWithin hM_est)
  have hle₂ := le_of_tendsto h2 (Eventually.mono self_mem_nhdsWithin hP_est)
  exact hsm.le_iff_le.mp (by linarith)

/-- **Strict a priori barrier enclosure** under `ODEBarrierHypotheses`: every solution `p` of the
oligopoly ODE lies strictly between `odeLowerMinus` and `odeUpperMinus` on `(-∞, 0)`, strictly
between `odeLowerPlus` and `odeUpperPlus` on `(0, ∞)`, has strictly positive derivative on
`ℝ \ {0}`, and has finite ordered limits at `0-` and `0+`. -/
private theorem odeSol_barrier_enclosure {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hp : IsOligopolyODESol K γc γd f g p) :
    (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∀ n ∈ ({0}ᶜ : Set ℝ), 0 < deriv p n) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧ p0M ≤ p0P) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, hfP_bnd⟩
  obtain ⟨hF_pos, hFb_pos, hFd, hFbd, hF_cd, hFb_cd⟩ := integrable_eff_derivs hf_cd hf_pos hf_int
  obtain ⟨hM_est, hP_est, hlims⟩ := odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  let φ0 : ℝ → ℝ := fun u ↦ u - g u
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  let z0 := Function.invFun φ0 0; let k := (K : ℝ) * γc
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  have hφ0_sm : StrictMono φ0 := strictMono_of_deriv_pos fun y ↦ by
    rw [((hasDerivAt_id' y).fun_sub (hgd y).hasDerivAt).deriv]; exact hδ.trans_le (hg_bnd y).1
  have hφM_sm : StrictMonoOn φM (Iic z0) := strictMonoOn_of_deriv_pos (convex_Iic z0)
    (((hF_cd.div hf_cd fun u ↦ (hf_pos u).ne').add contDiff_id).sub hg_cd).continuous.continuousOn
    fun y hy ↦ by
      have hq := ((hFd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
      rw [((hq.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]
      linarith [(hfM_bnd y (mem_Iic.mp (interior_subset hy))).1]
  have hφP_sm : StrictMonoOn φP (Ici z0) := strictMonoOn_of_deriv_pos (convex_Ici z0)
    ((((hFb_cd.div hf_cd fun u ↦ (hf_pos u).ne').neg).add contDiff_id).sub
      hg_cd).continuous.continuousOn fun y hy ↦ by
      have hq0 := (hFbd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne'
      have hq : HasDerivAt (fun u ↦ -(effSurvival f u / f u))
          (-deriv (fun u ↦ effSurvival f u / f u) y) y := hq0.deriv ▸ hq0.fun_neg
      rw [((hq.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]
      linarith [(hfP_bnd y (mem_Ici.mp (interior_subset hy))).1]
  have hM_le : ∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n ≤ odeUpperMinus K γc γd g n :=
    fun n hn ↦ by
      obtain ⟨hBpos, hAnn, _⟩ := hM_est n hn
      have hwA := hw_s.2.2.2.1 n; rw [odeNumA_apply] at hAnn hwA
      have hp_le_w : p n ≤ odeUpperMinus K γc γd g n := by
        have := hφ0_sm.le_iff_le.mp (show φ0 (p n + k * n) ≤
          φ0 (odeUpperMinus K γc γd g n + k * n) by dsimp [φ0, k]; linarith)
        linarith
      have hv_lt_p : odeLowerMinus K γc γd f g n < p n := by
        obtain ⟨_, hv_lt_z0, hvB⟩ := hv_s.2.2.1 n hn.le
        rw [odeDenMinus_def, odeNumA_apply] at hBpos hvB
        by_contra! hle
        have hmono := hφM_sm.monotoneOn ((by linarith : p n + k * n ≤
          odeUpperMinus K γc γd g n + k * n).trans (hw_s.2.2.2.2.1 n hn.le)) hv_lt_z0.le
          (by linarith)
        dsimp [φM, k] at hmono; linarith
      exact ⟨hv_lt_p, hp_le_w⟩
  have hP_le : ∀ n > 0, odeLowerPlus K γc γd g n ≤ p n ∧ p n < odeUpperPlus K γc γd f g n :=
    fun n hn ↦ by
      obtain ⟨hBneg, hAnp, _⟩ := hP_est n hn
      have hwA := hw_s.2.2.2.1 n; rw [← hw_s.1] at hwA; rw [odeNumA_apply] at hAnp hwA
      have hw_le_p : odeLowerPlus K γc γd g n ≤ p n := by
        have := hφ0_sm.le_iff_le.mp (show φ0 (odeLowerPlus K γc γd g n + k * n) ≤
          φ0 (p n + k * n) by dsimp [φ0, k]; linarith)
        linarith
      have hp_lt_v : p n < odeUpperPlus K γc γd f g n := by
        obtain ⟨_, hv_gt_z0, hvB⟩ := hvP_s.2.2.1 n hn.le
        have hw_z0 := hw_s.2.2.2.2.2.1 n hn.le; rw [← hw_s.1] at hw_z0
        rw [odeDenPlus_def, odeNumA_apply] at hBneg hvB
        by_contra! hle
        have hmono := hφP_sm.monotoneOn hv_gt_z0.le
          (hw_z0.trans (show odeLowerPlus K γc γd g n + (K : ℝ) * γc * n ≤
            p n + (K : ℝ) * γc * n by linarith))
          (show odeUpperPlus K γc γd f g n + (K : ℝ) * γc * n ≤
            p n + (K : ℝ) * γc * n by linarith)
        dsimp [φP] at hmono; linarith
      exact ⟨hw_le_p, hp_lt_v⟩
  have hM_strict : ∀ n < 0, p n < odeUpperMinus K γc γd g n := fun n hn ↦ by
    refine (hM_le n hn).2.lt_of_ne fun heq ↦ ?_
    obtain ⟨w', hw'_d, _, _, hw'_pos⟩ := hw_s.2.2.2.2.2.2 n
    have hmin : IsLocalMin (fun t ↦ odeUpperMinus K γc γd g t - p t) n :=
      Eventually.mono (Iio_mem_nhds hn) fun t ht ↦ by
        simp only [heq, sub_self, sub_nonneg]; exact (hM_le t ht).2
    have hpd : HasDerivAt p 0 n := by
      simpa only [heq, hw_s.2.2.2.1 n, mul_zero, zero_div] using hasDerivAt_odeSol_minus hp hn
    linarith [hmin.hasDerivAt_eq_zero (hw'_d.sub hpd)]
  have hP_strict : ∀ n > 0, odeLowerPlus K γc γd g n < p n := fun n hn ↦ by
    refine (hP_le n hn).1.lt_of_ne fun heq ↦ ?_
    obtain ⟨w', hw'_d, _, _, hw'_pos⟩ := hw_s.2.2.2.2.2.2 n
    have hmin : IsLocalMin (fun t ↦ p t - odeLowerPlus K γc γd g t) n :=
      Eventually.mono (Ioi_mem_nhds hn) fun t ht ↦ by
        simp only [← heq, sub_self, sub_nonneg]; exact (hP_le t ht).1
    have hpd : HasDerivAt p 0 n := by
      have hA0 : odeNumA K γc γd g n (p n) = 0 := by rw [← heq, hw_s.1]; exact hw_s.2.2.2.1 n
      simpa only [hA0, mul_zero, zero_div] using hasDerivAt_odeSol_plus hp hn
    rw [hw_s.1] at hmin; linarith [hmin.hasDerivAt_eq_zero (hpd.sub hw'_d)]
  have hcK : 0 < ((K : ℝ) - 1) * γc :=
    mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  refine ⟨fun n hn ↦ ⟨(hM_le n hn).1, hM_strict n hn⟩,
    fun n hn ↦ ⟨hP_strict n hn, (hP_le n hn).2⟩, fun n hn ↦ ?_, hlims⟩
  rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn) with hn' | hn'
  · have hb := odeNumA_odeDenMinus_bounds hB hn'.le (hM_le n hn').1.le (hM_strict n hn').le
    rw [(hasDerivAt_odeSol_minus hp hn').deriv]
    exact div_pos (mul_pos hcK (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hM_strict n hn'))) hb.1))
      (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hM_le n hn').1)) hb.2.2.1)
  · have hb := odeNumA_odeDenPlus_bounds hB hn'.le (hP_strict n hn').le (hP_le n hn').2.le
    rw [(hasDerivAt_odeSol_plus hp hn').deriv]
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcK (by
      linarith [mul_pos hδ (sub_pos.mpr (hP_strict n hn')), hb.2.1]))
      (by linarith [mul_pos hδ (sub_pos.mpr (hP_le n hn').2), hb.2.2.2])



private lemma params_satisfies_barrier_hypotheses (M : LiqProvision.Oligopoly.Params)
    (hS : M.Standing) (h21 : M.Assumption21) (h37 : M.Assumption37) :
    ∃ δ Cf : ℝ, ODEBarrierHypotheses M.K M.γc M.γd
      (LiqProvision.Oligopoly.dens M) (LiqProvision.Oligopoly.condMean M) δ 1 Cf := by
  have hfS := LiqProvThm311ExCore.PosLogConcavePDF.of_standing hS.2.2.2.1 h21.1
  have hfM := LiqProvThm311ExCore.posLogConcavePDF_scaledPDF
    (LiqProvThm311ExCore.PosLogConcavePDF.of_standing hS.2.2.2.2 h21.2)
    (neg_ne_zero.mpr hS.2.1.ne')
  have hf_lc : LiqProvThm311ExCore.PosLogConcavePDF (LiqProvision.Oligopoly.dens M) :=
    LiqProvThm311ExCore.dens_eq_pdfConv hS.2.1 ▸ LiqProvThm311ExCore.posLogConcavePDF_pdfConv hfS hfM
  have hf_cd : ContDiff ℝ 1 (LiqProvision.Oligopoly.dens M) :=
    LiqProvThm311ExCore.dens_eq_pdfConv hS.2.1 ▸ LiqProvThm311ExCore.contDiff_pdfConv hfS hfM
  have hg_cd : ContDiff ℝ 1 (LiqProvision.Oligopoly.condMean M) :=
    LiqProvThm311ExCore.condMean_eq_condMeanConvPDF hS.2.1 ▸ LiqProvThm311ExCore.contDiff_condMeanConvPDF hfS hfM
  have hg_pos : ∀ y, 0 < deriv (LiqProvision.Oligopoly.condMean M) y := fun y =>
    LiqProvThm311ExCore.condMean_eq_condMeanConvPDF hS.2.1 ▸ LiqProvThm311ExCore.deriv_pos_condMeanConvPDF hfS hfM y
  obtain ⟨δ, hδ, hδ_le⟩ := LiqProvThm311ExCore.exists_pos_one_sub_deriv_of_params M hS h21 h37
  let f := LiqProvision.Oligopoly.dens M; let g := LiqProvision.Oligopoly.condMean M
  obtain ⟨hF_pos, hFb_pos, _, _, _, _, hφM_cd, hφM_d, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_lc.pos hf_lc.integrable
  have hCg_le : (1 : ℝ) ≤ (M.γd + (M.K : ℝ) * M.γc) / ((M.K : ℝ) * M.γc) := by
    rw [one_le_div (by have := hS.1; have := hS.2.1; positivity)]; linarith [hS.2.2.1]
  obtain ⟨xStar, _, hleft, hright⟩ := hf_lc.exists_mode_rightDeriv
  have hf_diff := hf_cd.differentiable one_ne_zero
  have hdr (y : ℝ) : derivWithin f (Ioi y) y = deriv f y :=
    (hf_diff y).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi y)
  let z0 := Function.invFun (fun u : ℝ => u - g u) 0
  let φM : ℝ → ℝ := fun u => effCDF f u / f u + u - g u
  let φP : ℝ → ℝ := fun u => -(effSurvival f u / f u) + u - g u
  have hne : (Icc (min xStar z0) (max xStar z0)).Nonempty := nonempty_Icc.mpr min_le_max
  obtain ⟨m₁, _, hm₁⟩ :=
    isCompact_Icc.exists_isMaxOn hne (contDiff_one_iff_deriv.mp hφM_cd).2.continuousOn
  obtain ⟨m₂, _, hm₂⟩ :=
    isCompact_Icc.exists_isMaxOn hne (contDiff_one_iff_deriv.mp hφP_cd).2.continuousOn
  have hd_S (y : ℝ) :=
    (hf_lc.hasDerivAt_survival y).fun_div (hf_diff y).hasDerivAt (hf_lc.pos y).ne'
  refine ⟨δ, max 2 (max (deriv φM m₁) (deriv φP m₂)), hS.1, hS.2.1, hS.2.2.1, hδ, zero_lt_one,
    by positivity, hf_cd, hg_cd, hf_lc.pos, hf_lc.integrable, hCg_le,
    fun y => ⟨hδ_le y, by linarith [hg_pos y]⟩,
    fun y => (by linarith [hg_pos y] : 1 - deriv g y < 1).trans_le hCg_le,
    fun y hy => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · have hnn := hf_lc.deriv_cdf_div_nonneg hf_cd y
    simp only [← effCDF_def] at hnn; linarith [hδ_le y]
  · by_cases hyx : y < xStar
    · have hFd := hf_lc.deriv_cdf_div_eq hf_cd y; simp only [← effCDF_def] at hFd
      have hle1 : deriv (fun u => effCDF f u / f u) y ≤ 1 := by
        rw [hFd, div_le_one (sq_pos_of_pos (hf_lc.pos y))]
        nlinarith [(hF_pos y).le, show 0 ≤ deriv f y from hdr y ▸ hleft y hyx]
      linarith [hg_pos y, le_max_left (2 : ℝ) (max (deriv φM m₁) (deriv φP m₂))]
    · have h : deriv φM y ≤ deriv φM m₁ :=
        hm₁ ⟨(min_le_left _ _).trans (not_lt.mp hyx), hy.trans (le_max_right _ _)⟩
      exact (hφM_d y ▸ h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hnn := hf_lc.deriv_neg_survival_div_nonneg hf_cd y
    simp only [← effSurvival_def] at hnn
    have hd_S' : HasDerivAt (fun u => effSurvival f u / f u)
        ((-f y * f y - effSurvival f y * deriv f y) / f y ^ 2) y := hd_S y
    rw [hd_S'.fun_neg.deriv] at hnn
    rw [hd_S'.deriv]; linarith [hδ_le y]
  · by_cases hyx : xStar ≤ y
    · have hle1 : -deriv (fun u => effSurvival f u / f u) y ≤ 1 := by
        have hd_S' : HasDerivAt (fun u => effSurvival f u / f u)
            ((-f y * f y - effSurvival f y * deriv f y) / f y ^ 2) y := hd_S y
        rw [hd_S'.deriv, show -((-f y * f y - effSurvival f y * deriv f y) / f y ^ 2) =
          (f y ^ 2 + effSurvival f y * deriv f y) / f y ^ 2 by ring,
          div_le_one (sq_pos_of_pos (hf_lc.pos y))]
        nlinarith [(hFb_pos y).le, show deriv f y ≤ 0 from hdr y ▸ hright y hyx]
      linarith [hg_pos y, le_max_left (2 : ℝ) (max (deriv φM m₁) (deriv φP m₂))]
    · have h : deriv φP y ≤ deriv φP m₂ :=
        hm₂ ⟨(min_le_right _ _).trans hy, (not_le.mp hyx).le.trans (le_max_left _ _)⟩
      exact (hφP_d y ▸ h).trans ((le_max_right _ _).trans (le_max_right _ _))


section ThreeArgDefinitions

/-- Three-variable effective type `y(n, x, z) = z + γ_c n + γ_c (K - 1) x`
(`July26.tex:1140-1141`). -/
private noncomputable def effY3 (K : ℕ) (γc n x z : ℝ) : ℝ :=
  z + γc * n + γc * ((K : ℝ) - 1) * x

private theorem effY3_def (K : ℕ) (γc n x z : ℝ) :
    effY3 K γc n x z = z + γc * n + γc * ((K : ℝ) - 1) * x := by
  rfl

@[simp]
private theorem effY3_apply (K : ℕ) (γc n x z : ℝ) :
    effY3 K γc n x z = z + γc * n + γc * ((K : ℝ) - 1) * x := by
  rfl

private theorem effY3_diag (K : ℕ) (γc n z : ℝ) :
    effY3 K γc n n z = z + (K : ℝ) * γc * n := by
  simp only [effY3_apply]
  ring

/-- Three-variable numerator `A(n, x, z) = γ_d n - z + g(y(n, x, z))` (`July26.tex:1155`). -/
private noncomputable def odeNumA3 (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  γd * n - z + g (effY3 K γc n x z)

private theorem odeNumA3_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n x z : ℝ) :
    odeNumA3 K γc γd g n x z = γd * n - z + g (effY3 K γc n x z) := by
  rfl

@[simp]
private theorem odeNumA3_apply (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n x z : ℝ) :
    odeNumA3 K γc γd g n x z = γd * n - z + g (effY3 K γc n x z) := by
  rfl

private theorem odeNumA3_diag (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n z : ℝ) :
    odeNumA3 K γc γd g n n z = odeNumA K γc γd g n z := by
  simp only [odeNumA3_apply, effY3_diag, odeNumA_apply]

/-- Three-variable left denominator `B_-(n, x, z) = (F/f)(y(n, x, z)) - A(n, x, z)`
(`July26.tex:1156`). -/
private noncomputable def odeDenMinus3 (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  effCDF f (effY3 K γc n x z) / f (effY3 K γc n x z) - odeNumA3 K γc γd g n x z

private theorem odeDenMinus3_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    odeDenMinus3 K γc γd f g n x z =
      effCDF f (effY3 K γc n x z) / f (effY3 K γc n x z) - odeNumA3 K γc γd g n x z := by
  rfl

@[simp]
private theorem odeDenMinus3_apply (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    odeDenMinus3 K γc γd f g n x z =
      effCDF f (effY3 K γc n x z) / f (effY3 K γc n x z) - odeNumA3 K γc γd g n x z := by
  rfl

private theorem odeDenMinus3_diag (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenMinus3 K γc γd f g n n z = odeDenMinus K γc γd f g n z := by
  simp only [odeDenMinus3_apply, effY3_diag, odeNumA3_diag, odeDenMinus_def]

/-- Three-variable right denominator `B_+(n, x, z) = -(\ol F/f)(y(n, x, z)) - A(n, x, z)`
(`July26.tex:1157`). -/
private noncomputable def odeDenPlus3 (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  -(effSurvival f (effY3 K γc n x z) / f (effY3 K γc n x z)) - odeNumA3 K γc γd g n x z

private theorem odeDenPlus3_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    odeDenPlus3 K γc γd f g n x z =
      -(effSurvival f (effY3 K γc n x z) / f (effY3 K γc n x z)) -
        odeNumA3 K γc γd g n x z := by
  rfl

@[simp]
private theorem odeDenPlus3_apply (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    odeDenPlus3 K γc γd f g n x z =
      -(effSurvival f (effY3 K γc n x z) / f (effY3 K γc n x z)) -
        odeNumA3 K γc γd g n x z := by
  rfl

private theorem odeDenPlus3_diag (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n z : ℝ) :
    odeDenPlus3 K γc γd f g n n z = odeDenPlus K γc γd f g n z := by
  simp only [odeDenPlus3_apply, effY3_diag, odeNumA3_diag, odeDenPlus_def]

/-- Three-variable left Fubini integrand `\eta_-(n, x, z)` (`July26.tex:1140`). -/
private noncomputable def etaMinus3 (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  (γd * n - z) * effCDF f (effY3 K γc n x z) + ∫ t in Set.Iic (effY3 K γc n x z), g t * f t

private theorem etaMinus3_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    etaMinus3 K γc γd f g n x z =
      (γd * n - z) * effCDF f (effY3 K γc n x z) +
        ∫ t in Set.Iic (effY3 K γc n x z), g t * f t := by
  rfl

@[simp]
private theorem etaMinus3_apply (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    etaMinus3 K γc γd f g n x z =
      (γd * n - z) * effCDF f (effY3 K γc n x z) +
        ∫ t in Set.Iic (effY3 K γc n x z), g t * f t := by
  rfl

/-- Three-variable right Fubini integrand `\eta_+(n, x, z)` (`July26.tex:1141`). -/
private noncomputable def etaPlus3 (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) : ℝ :=
  (z - γd * n) * effSurvival f (effY3 K γc n x z) -
    ∫ t in Set.Ioi (effY3 K γc n x z), g t * f t

private theorem etaPlus3_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    etaPlus3 K γc γd f g n x z =
      (z - γd * n) * effSurvival f (effY3 K γc n x z) -
        ∫ t in Set.Ioi (effY3 K γc n x z), g t * f t := by
  rfl

@[simp]
private theorem etaPlus3_apply (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n x z : ℝ) :
    etaPlus3 K γc γd f g n x z =
      (z - γd * n) * effSurvival f (effY3 K γc n x z) -
        ∫ t in Set.Ioi (effY3 K γc n x z), g t * f t := by
  rfl

end ThreeArgDefinitions

section IntegrabilityAndPartials

private lemma eff_abs_gf_integrable {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    Integrable (fun y ↦ |y| * f y) volume ∧ Integrable (fun y ↦ g y * f y) volume := by
  rcases assG_iff.mp hG with ⟨hg_cd, C, _, hCg⟩
  have h1 : Integrable (fun y ↦ |y| * f y) volume := (hf_int.add hf2_int).mono'
    (continuous_abs.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, (hf_pos y).le])
  refine ⟨h1, ((hf_int.add h1).const_mul C).mono'
    (hg_cd.continuous.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      exact (mul_le_mul_of_nonneg_right (hCg y) (hf_pos y).le).trans_eq (by ring))⟩

private lemma eff_pos_deriv_pt {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      (∀ y, HasDerivAt (effCDF f) (f y) y) ∧ (∀ y, HasDerivAt (effSurvival f) (-f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Iic x, g t * f t) (g y * f y) y) ∧
      (∀ y, HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, g t * f t) (-(g y * f y)) y) := by
  obtain ⟨_, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cont hf_int hf2_int
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Set.Ioc a b ⊆ s) :
      0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hIic {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Iic x, h t) (h y) y :=
    (show (fun x ↦ ∫ t in Set.Iic x, h t) = fun x ↦ (∫ t in Set.Iic (0 : ℝ), h t) +
        ∫ t in (0 : ℝ)..x, h t from funext fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [← Iic_union_Ioc_eq_Iic hx, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn, intervalIntegral.integral_of_le hx]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := x) (b := x) (c := 0) le_rfl)
          measurableSet_Ioc hi.integrableOn hi.integrableOn
        rw [Iic_union_Ioc_eq_Iic hx] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]; linarith) ▸
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
        (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).const_add _
  have hIoi {h : ℝ → ℝ} (hc : Continuous h) (hi : Integrable h volume) (y : ℝ) :
      HasDerivAt (fun x ↦ ∫ t in Set.Ioi x, h t) (-h y) y :=
    (show (fun x ↦ ∫ t in Set.Ioi x, h t) = fun x ↦ (∫ t, h t) - ∫ t in Set.Iic x, h t from
      funext fun x ↦ by
        have hs := integral_add_compl (measurableSet_Iic (a := x)) hi
        rw [Set.compl_Iic] at hs; linarith) ▸ ((hIic hc hi y).const_sub _).congr_deriv (by ring)
  have hgf_c := (assG_iff.mp hG).1.continuous.mul hf_cont
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    fun y ↦ (hIic hf_cont hf_int y).congr_of_eventuallyEq (Eventually.of_forall (effCDF_def f)),
    fun y ↦ (hIoi hf_cont hf_int y).congr_of_eventuallyEq
      (Eventually.of_forall (effSurvival_def f)),
    fun y ↦ hIic hgf_c hgf_int y, fun y ↦ hIoi hgf_c hgf_int y⟩

private lemma tendsto_setIntegral_Iic_atBot {h : ℝ → ℝ} (hi : Integrable h volume) :
    Tendsto (fun z : ℝ ↦ ∫ t in Set.Iic z, h t) atBot (𝓝 0) := by
  have h0 : Tendsto (fun z : ℝ ↦ ∫ t, (Set.Iic z).indicator h t) atBot (𝓝 (∫ _, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖h t‖)
      (Eventually.of_forall fun z ↦ hi.aestronglyMeasurable.indicator measurableSet_Iic)
      (Eventually.of_forall fun z ↦ ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ Set.Iic z <;> simp [ht])
      hi.norm (ae_of_all _ fun t ↦ tendsto_const_nhds.congr'
        ((eventually_lt_atBot t).mono fun z hz ↦ by
          dsimp only
          rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hz))]))
  rw [integral_zero] at h0
  exact h0.congr fun z ↦ MeasureTheory.integral_indicator measurableSet_Iic

private lemma tendsto_setIntegral_Ioi_atTop {h : ℝ → ℝ} (hi : Integrable h volume) :
    Tendsto (fun z : ℝ ↦ ∫ t in Set.Ioi z, h t) atTop (𝓝 0) := by
  have h0 : Tendsto (fun z : ℝ ↦ ∫ t, (Set.Ioi z).indicator h t) atTop (𝓝 (∫ _, (0 : ℝ))) :=
    tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖h t‖)
      (Eventually.of_forall fun z ↦ hi.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun z ↦ ae_of_all _ fun t ↦ by
        by_cases ht : t ∈ Set.Ioi z <;> simp [ht])
      hi.norm (ae_of_all _ fun t ↦ tendsto_const_nhds.congr'
        ((eventually_gt_atTop t).mono fun z hz ↦ by
          dsimp only
          rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hz.le))]))
  rw [integral_zero] at h0
  exact h0.congr fun z ↦ MeasureTheory.integral_indicator measurableSet_Ioi

private lemma tendsto_setIntegral_Iic_atTop {h : ℝ → ℝ} (hi : Integrable h volume) :
    Tendsto (fun z : ℝ ↦ ∫ t in Set.Iic z, h t) atTop (𝓝 (∫ t, h t)) := by
  have heq (z : ℝ) : ∫ t in Set.Iic z, h t = (∫ t, h t) - ∫ t in Set.Ioi z, h t := by
    have hs := integral_add_compl (measurableSet_Iic (a := z)) hi
    rw [Set.compl_Iic] at hs; linarith
  have ht := (tendsto_const_nhds (x := ∫ t, h t)).sub (tendsto_setIntegral_Ioi_atTop hi)
  rw [sub_zero] at ht
  exact ht.congr fun z ↦ (heq z).symm

private lemma tendsto_setIntegral_Ioi_atBot {h : ℝ → ℝ} (hi : Integrable h volume) :
    Tendsto (fun z : ℝ ↦ ∫ t in Set.Ioi z, h t) atBot (𝓝 (∫ t, h t)) := by
  have heq (z : ℝ) : ∫ t in Set.Ioi z, h t = (∫ t, h t) - ∫ t in Set.Iic z, h t := by
    have hs := integral_add_compl (measurableSet_Iic (a := z)) hi
    rw [Set.compl_Iic] at hs; linarith
  have ht := (tendsto_const_nhds (x := ∫ t, h t)).sub (tendsto_setIntegral_Iic_atBot hi)
  rw [sub_zero] at ht
  exact ht.congr fun z ↦ (heq z).symm

private lemma eff_pos_of_int {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) := by
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Set.Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self⟩

private lemma tendsto_abs_mul_effCDF_atBot {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hf1_int : Integrable (fun y ↦ |y| * f y) volume) :
    Tendsto (fun z : ℝ ↦ |z| * effCDF f z) atBot (𝓝 0) := by
  refine squeeze_zero_norm' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ ?_)
    (tendsto_setIntegral_Iic_atBot hf1_int)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, effCDF_def,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ (hf_pos _).le),
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on (hf_int.integrableOn.const_mul |z|) hf1_int.integrableOn
    measurableSet_Iic fun t ht ↦ ?_
  rw [abs_of_nonpos hz, abs_of_nonpos (ht.trans hz)]
  exact mul_le_mul_of_nonneg_right (neg_le_neg ht) (hf_pos t).le

private lemma tendsto_abs_mul_effSurvival_atTop {f : ℝ → ℝ} (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (hf1_int : Integrable (fun y ↦ |y| * f y) volume) :
    Tendsto (fun z : ℝ ↦ |z| * effSurvival f z) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun z hz ↦ ?_)
    (tendsto_setIntegral_Ioi_atTop hf1_int)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, effSurvival_def,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (hf_pos _).le),
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_mono_on (hf_int.integrableOn.const_mul |z|) hf1_int.integrableOn
    measurableSet_Ioi fun t ht ↦ ?_
  rw [abs_of_nonneg hz, abs_of_nonneg (hz.trans ht.le)]
  exact mul_le_mul_of_nonneg_right ht.le (hf_pos t).le

private lemma tendsto_const_add_atBot {h : ℝ → ℝ} (c : ℝ) (hh : Tendsto h atBot atBot) :
    Tendsto (fun t ↦ c + h t) atBot atBot :=
  tendsto_atBot.mpr fun B ↦ (hh.eventually (eventually_le_atBot (B - c))).mono fun _ ht ↦
    by linarith

private lemma tendsto_const_add_atTop {h : ℝ → ℝ} (c : ℝ) (hh : Tendsto h atTop atTop) :
    Tendsto (fun t ↦ c + h t) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ (hh.eventually (eventually_ge_atTop (B - c))).mono fun _ ht ↦
    by linarith

private lemma le_of_hasDerivAt_nonneg_Ioo {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ φ' x) : φ a ≤ φ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hc hd
  have hdiff : φ b - φ a = φ' ξ * (b - a) :=
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
  linarith [mul_nonneg (hnn ξ hξ) (sub_nonneg.mpr hab)]

private lemma ge_of_hasDerivAt_nonpos_Ioo {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hnp : ∀ x ∈ Ioo a b, φ' x ≤ 0) : φ b ≤ φ a := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hc hd
  have hdiff : φ b - φ a = φ' ξ * (b - a) :=
    (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
  linarith [mul_nonpos_of_nonpos_of_nonneg (hnp ξ hξ) (sub_nonneg.mpr hab)]

private lemma eff_div_hasDerivAt {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) (y : ℝ) :
    HasDerivAt (fun u ↦ effCDF f u / f u) (deriv (fun u ↦ effCDF f u / f u) y) y ∧
      HasDerivAt (fun u ↦ effSurvival f u / f u)
        (deriv (fun u ↦ effSurvival f u / f u) y) y := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ t, f t := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hFd : HasDerivAt (effCDF f) (f y) y := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ x in (0 : ℝ)..t, f x := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 y)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hf_cont.continuousAt).const_add _
  have hFbd : HasDerivAt (effSurvival f) (-f y) y :=
    (show effSurvival f = fun t ↦ (∫ x, f x) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hFd.const_sub _)
  have hfd := (hf_cd.differentiable one_ne_zero y).hasDerivAt
  exact ⟨(hFd.fun_div hfd (hf_pos y).ne').differentiableAt.hasDerivAt,
    (hFbd.fun_div hfd (hf_pos y).ne').differentiableAt.hasDerivAt⟩

end IntegrabilityAndPartials

section PartialsAndMonotonicity

private lemma odeSol_limit_props {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hp : IsOligopolyODESol K γc γd f g p) :
    Tendsto p (𝓝[<] 0) (𝓝 (limUnder (𝓝[<] 0) p)) ∧
      Tendsto p (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) p)) ∧
      limUnder (𝓝[<] 0) p ≤ limUnder (𝓝[>] 0) p ∧
      sInf {u : ℝ | effCDF f u / f u + u - g u = 0} ≤ limUnder (𝓝[<] 0) p ∧
      limUnder (𝓝[>] 0) p ≤ sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0} ∧
      (∀ t < 0, p t < limUnder (𝓝[<] 0) p) ∧
      (∀ t > 0, limUnder (𝓝[>] 0) p < p t) := by
  obtain ⟨hM, hP, _, p0M, p0P, h0M, h0P, h0le⟩ := odeSol_barrier_enclosure hB hp
  have hM_eq : limUnder (𝓝[<] 0) p = p0M := h0M.limUnder_eq
  have hP_eq : limUnder (𝓝[>] 0) p = p0P := h0P.limUnder_eq
  rw [hM_eq, hP_eq]
  have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  have hv_lim : Tendsto (odeLowerMinus K γc γd f g) (𝓝[<] 0)
      (𝓝 (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})) :=
    hv_s.1 ▸ (hv_s.2.1 0 (mem_Iic.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self)
  have hvP_lim : Tendsto (odeUpperPlus K γc γd f g) (𝓝[>] 0)
      (𝓝 (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0})) :=
    hvP_s.1 ▸ (hvP_s.2.1 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hsm := (isOligopolyODESol_iff.mp hp).1
  refine ⟨h0M, h0P, h0le,
    le_of_tendsto_of_tendsto hv_lim h0M
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hM t ht).1.le),
    le_of_tendsto_of_tendsto h0P hvP_lim
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hP t ht).2.le),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hlt : p t < p (t / 2) := hsm ht.ne (by linarith : t / 2 ≠ 0) (by linarith)
    have hle : p (t / 2) ≤ p0M := ge_of_tendsto h0M (eventually_of_mem
      (Ioo_mem_nhdsLT (by linarith : t / 2 < 0)) fun s hs ↦
        (hsm (by linarith : t / 2 ≠ 0) hs.2.ne hs.1).le)
    exact hlt.trans_le hle
  · have hlt : p (t / 2) < p t := hsm (by linarith : t / 2 ≠ 0) ht.ne' (by linarith)
    have hle : p0P ≤ p (t / 2) := le_of_tendsto h0P (eventually_of_mem
      (Ioo_mem_nhdsGT (by linarith : 0 < t / 2)) fun s hs ↦
        (hsm hs.1.ne' (by linarith : t / 2 ≠ 0) hs.2).le)
    exact hle.trans_lt hlt

private lemma effY3_hasDerivAt_fst (K : ℕ) (γc n x z : ℝ) :
    HasDerivAt (fun t ↦ effY3 K γc t x z) γc n := by
  have h0 := (((hasDerivAt_id' n).const_mul γc).const_add z).add_const
    (γc * ((K : ℝ) - 1) * x)
  exact ((show (fun t ↦ effY3 K γc t x z) =
      fun t ↦ z + γc * t + γc * ((K : ℝ) - 1) * x from funext fun t ↦ by
        simp only [effY3_apply]).symm ▸ h0).congr_deriv (by ring)

private lemma odeNumA3_hasDerivAt_fst {K : ℕ} {γc γd : ℝ} {g : ℝ → ℝ}
    (hg_cd : ContDiff ℝ 1 g) (n x z : ℝ) :
    HasDerivAt (fun t ↦ odeNumA3 K γc γd g t x z)
      (γd + deriv g (effY3 K γc n x z) * γc) n := by
  have hy_d := effY3_hasDerivAt_fst K γc n x z
  have hA := (((hasDerivAt_id' n).const_mul γd).sub_const z).fun_add
    ((hg_cd.differentiable one_ne_zero _).hasDerivAt.comp n hy_d)
  exact ((show (fun t ↦ odeNumA3 K γc γd g t x z) =
      fun t ↦ γd * t - z + g (effY3 K γc t x z) from funext fun t ↦ by
        simp only [odeNumA3_apply]).symm ▸ hA).congr_deriv (by ring)

private lemma odeNumA3_monotone_fst {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (x z : ℝ) :
    Monotone (fun n ↦ odeNumA3 K γc γd g n x z) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, _, _, _, _, hg_cd, _, _, hCg_le, hg_bnd, _⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hKγ : γc ≤ (K : ℝ) * γc := le_mul_of_one_le_left hγc.le hK1
  have hdiv : γd / ((K : ℝ) * γc) ≤ γd / γc := div_le_div_of_nonneg_left hγd hγc hKγ
  have hdg : ∀ y, 0 ≤ γd + γc * deriv g y := fun y ↦ by
    have h1 : 1 - deriv g y ≤ γd / ((K : ℝ) * γc) + 1 := by
      calc 1 - deriv g y ≤ Cg := (hg_bnd y).2
        _ ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) := hCg_le
        _ = γd / ((K : ℝ) * γc) + 1 := by field_simp [(mul_pos (by linarith : (0 : ℝ) < K) hγc).ne']
    have h2 : -deriv g y ≤ γd / γc := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hγc.le
    rw [mul_neg, mul_div_cancel₀ _ hγc.ne'] at h3
    linarith
  have hd (n : ℝ) : HasDerivAt (fun t ↦ odeNumA3 K γc γd g t x z)
      (γd + γc * deriv g (effY3 K γc n x z)) n :=
    (odeNumA3_hasDerivAt_fst hg_cd n x z).congr_deriv (by ring)
  exact monotone_of_deriv_nonneg (fun n ↦ (hd n).differentiableAt)
    fun n ↦ (hd n).deriv ▸ hdg _

private lemma odeDenMinus3_antitone_fst {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hFOli : AssFOli γc γd f g p)
    {n₁ n₂ x z : ℝ} (hn : n₁ ≤ n₂) (hy : effY3 K γc n₂ x z ≤ limUnder (𝓝[<] 0) p) :
    odeDenMinus3 K γc γd f g n₂ x z ≤ odeDenMinus3 K γc γd f g n₁ x z := by
  rw [assFOli_def] at hFOli
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  have hd (n : ℝ) : HasDerivAt (fun t ↦ odeDenMinus3 K γc γd f g t x z)
      (γc * (deriv (fun u ↦ effCDF f u / f u) (effY3 K γc n x z) -
        deriv g (effY3 K γc n x z)) - γd) n := by
    have hq_d := (eff_div_hasDerivAt hf_cd hf_pos hf_int (effY3 K γc n x z)).1.comp n
      (effY3_hasDerivAt_fst K γc n x z)
    exact (hq_d.fun_sub (odeNumA3_hasDerivAt_fst hg_cd n x z)).congr_deriv (by ring)
  refine ge_of_hasDerivAt_nonpos_Ioo hn
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t) fun t ht ↦ ?_
  have hyt : effY3 K γc t x z ≤ limUnder (𝓝[<] 0) p := by
    have : effY3 K γc t x z ≤ effY3 K γc n₂ x z := by
      simp only [effY3_apply]; nlinarith [ht.2.le]
    exact this.trans hy
  have hF_le := mul_le_mul_of_nonneg_left (hFOli.1 _ hyt) hγc.le
  rw [mul_div_cancel₀ _ hγc.ne'] at hF_le
  linarith

private lemma odeDenPlus3_antitone_fst {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hFOli : AssFOli γc γd f g p)
    {n₁ n₂ x z : ℝ} (hn : n₁ ≤ n₂) (hy : limUnder (𝓝[>] 0) p ≤ effY3 K γc n₁ x z) :
    odeDenPlus3 K γc γd f g n₂ x z ≤ odeDenPlus3 K γc γd f g n₁ x z := by
  rw [assFOli_def] at hFOli
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  have hd (n : ℝ) : HasDerivAt (fun t ↦ odeDenPlus3 K γc γd f g t x z)
      (γc * (deriv (fun u ↦ -(effSurvival f u / f u)) (effY3 K γc n x z) -
        deriv g (effY3 K γc n x z)) - γd) n := by
    have hq_d : HasDerivAt (fun u ↦ -(effSurvival f u / f u))
        (deriv (fun u ↦ -(effSurvival f u / f u)) (effY3 K γc n x z)) (effY3 K γc n x z) :=
      (eff_div_hasDerivAt hf_cd hf_pos hf_int
        (effY3 K γc n x z)).2.fun_neg.differentiableAt.hasDerivAt
    refine ((hq_d.comp n (effY3_hasDerivAt_fst K γc n x z)).fun_sub
      (odeNumA3_hasDerivAt_fst hg_cd n x z)).congr_deriv ?_
    ring
  refine ge_of_hasDerivAt_nonpos_Ioo hn
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t) fun t ht ↦ ?_
  have hyt : limUnder (𝓝[>] 0) p ≤ effY3 K γc t x z := by
    have : effY3 K γc n₁ x z ≤ effY3 K γc t x z := by
      simp only [effY3_apply]; nlinarith [ht.1.le]
    exact hy.trans this
  have hF_le := mul_le_mul_of_nonneg_left (hFOli.2 _ hyt) hγc.le
  rw [mul_div_cancel₀ _ hγc.ne'] at hF_le
  linarith

private lemma barrier_phiM_nonneg_of_ge_yMinus {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {u : ℝ}
    (hu : sInf {y : ℝ | effCDF f y / f y + y - g y = 0} ≤ u) :
    0 ≤ effCDF f u / f u + u - g u := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  have hF_pos := (eff_pos_of_int hf_pos hf_cd.continuous hf_int).1
  have hw_s := odeUpperMinus_props hB
  have hv_s := odeLowerMinus_props hB
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  let yMinus := sInf {y : ℝ | effCDF f y / f y + y - g y = 0}
  have hz0_eq : z0 - g z0 = 0 := by
    have hA := hw_s.2.2.2.1 0
    rw [hw_s.2.1, odeNumA_apply] at hA
    simp only [mul_zero, zero_sub, add_zero] at hA
    linarith
  have hyM_eq : effCDF f yMinus / f yMinus + yMinus - g yMinus = 0 := by
    have hB0 := (hv_s.2.2.1 0 le_rfl).2.2
    rw [hv_s.1, odeDenMinus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0
    linarith
  have hg_diff := hg_cd.differentiable one_ne_zero
  rcases le_or_gt u z0 with huz | hzu
  · let φ : ℝ → ℝ := fun y ↦ effCDF f y / f y + y - g y
    have hd (y : ℝ) : HasDerivAt φ (1 + deriv (fun t ↦ effCDF f t / f t) y - deriv g y) y := by
      have h1 := ((eff_div_hasDerivAt hf_cd hf_pos hf_int y).1.fun_add (hasDerivAt_id y)).fun_sub
        (hg_diff y).hasDerivAt
      exact h1.congr_deriv (by ring)
    have hc : ContinuousOn φ (Icc yMinus u) :=
      (continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt).continuousOn
    have hle := le_of_hasDerivAt_nonneg_Ioo hu hc (fun y _ ↦ hd y) fun y hy ↦
      hδ.le.trans (hfM_bnd y (hy.2.le.trans huz)).1
    change φ yMinus ≤ φ u at hle
    linarith
  · have hd (y : ℝ) : HasDerivAt (fun t ↦ t - g t) (1 - deriv g y) y :=
      (hasDerivAt_id y).fun_sub (hg_diff y).hasDerivAt
    have hc : ContinuousOn (fun t ↦ t - g t) (Icc z0 u) :=
      (continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt).continuousOn
    have hle := le_of_hasDerivAt_nonneg_Ioo hzu.le hc (fun y _ ↦ hd y) fun y _ ↦
      hδ.le.trans (hg_bnd y).1
    have hdiv : 0 < effCDF f u / f u := div_pos (hF_pos u) (hf_pos u)
    change z0 - g z0 ≤ u - g u at hle
    linarith

private lemma barrier_phiP_nonpos_of_le_yPlus {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {u : ℝ}
    (hu : u ≤ sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}) :
    -(effSurvival f u / f u) + u - g u ≤ 0 := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  have hFb_pos := (eff_pos_of_int hf_pos hf_cd.continuous hf_int).2
  have hw_s := odeUpperMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  let z0 := Function.invFun (fun y : ℝ ↦ y - g y) 0
  let yPlus := sSup {y : ℝ | -(effSurvival f y / f y) + y - g y = 0}
  have hz0_eq : z0 - g z0 = 0 := by
    have hA := hw_s.2.2.2.1 0
    rw [hw_s.2.1, odeNumA_apply] at hA
    simp only [mul_zero, zero_sub, add_zero] at hA
    linarith
  have hyP_eq : -(effSurvival f yPlus / f yPlus) + yPlus - g yPlus = 0 := by
    have hB0 := (hvP_s.2.2.1 0 le_rfl).2.2
    rw [hvP_s.1, odeDenPlus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0
    linarith
  have hg_diff := hg_cd.differentiable one_ne_zero
  rcases le_or_gt z0 u with hzu | huz
  · let φ : ℝ → ℝ := fun y ↦ -(effSurvival f y / f y) + y - g y
    have hd (y : ℝ) :
        HasDerivAt φ (1 - deriv (fun t ↦ effSurvival f t / f t) y - deriv g y) y := by
      have hq := (eff_div_hasDerivAt hf_cd hf_pos hf_int y).2
      have h1 := (hq.fun_neg.fun_add (hasDerivAt_id y)).fun_sub (hg_diff y).hasDerivAt
      exact h1.congr_deriv (by ring)
    have hc : ContinuousOn φ (Icc u yPlus) :=
      (continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt).continuousOn
    have hle := le_of_hasDerivAt_nonneg_Ioo hu hc (fun y _ ↦ hd y) fun y hy ↦
      hδ.le.trans (hfP_bnd y (hzu.trans hy.1.le)).1
    change φ u ≤ φ yPlus at hle
    linarith
  · have hd (y : ℝ) : HasDerivAt (fun t ↦ t - g t) (1 - deriv g y) y :=
      (hasDerivAt_id y).fun_sub (hg_diff y).hasDerivAt
    have hc : ContinuousOn (fun t ↦ t - g t) (Icc u z0) :=
      (continuous_iff_continuousAt.mpr fun y ↦ (hd y).continuousAt).continuousOn
    have hle := le_of_hasDerivAt_nonneg_Ioo huz.le hc (fun y _ ↦ hd y) fun y _ ↦
      hδ.le.trans (hg_bnd y).1
    have hdiv : 0 < effSurvival f u / f u := div_pos (hFb_pos u) (hf_pos u)
    change u - g u ≤ z0 - g z0 at hle
    linarith

/-- Nonnegativity of `odeDenMinus3 K γc γd f g n 0 z` for `n < 0` and `p_*(0-) ≤ z`
(`July26.tex:1176-1182`). -/
private theorem odeDenMinus3_zero_nonneg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n z : ℝ} (hn : n < 0) (hz : limUnder (𝓝[<] 0) p ≤ z) :
    0 ≤ odeDenMinus3 K γc γd f g n 0 z := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, hγd, _⟩
  obtain ⟨_, _, _, hyM_le, _⟩ := odeSol_limit_props hB hp
  let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
  have hyM_eq : effCDF f yMinus / f yMinus + yMinus - g yMinus = 0 := by
    have hv_s := odeLowerMinus_props hB
    have hB0 := (hv_s.2.2.1 0 le_rfl).2.2
    rw [hv_s.1, odeDenMinus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0
    linarith
  by_cases hy : yMinus ≤ z + γc * n
  · have hid : odeDenMinus3 K γc γd f g n 0 z =
        (effCDF f (z + γc * n) / f (z + γc * n) + (z + γc * n) - g (z + γc * n)) -
          (γd + γc) * n := by
      simp only [odeDenMinus3_apply, odeNumA3_apply, effY3_apply, mul_zero, add_zero]; ring
    rw [hid]
    have h1 := barrier_phiM_nonneg_of_ge_yMinus hB hy
    have h2 : (γd + γc) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hn.le
    linarith
  · push Not at hy
    let n' := (yMinus - z) / γc
    have hnn' : n ≤ n' := (le_div_iff₀ hγc).mpr (by linarith)
    have hn'0 : n' ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hyM_le.trans hz]) hγc.le
    have hy_eq : effY3 K γc n' 0 z = yMinus := by
      simp only [effY3_apply, mul_zero, add_zero, n']; rw [mul_div_cancel₀ _ hγc.ne']; ring
    have hanti := odeDenMinus3_antitone_fst hB hFOli (x := 0) (z := z) hnn'
      (hy_eq.symm ▸ hyM_le)
    have hB' : odeDenMinus3 K γc γd f g n' 0 z = -(γd + γc) * n' := by
      simp only [odeDenMinus3_apply, odeNumA3_apply, hy_eq]
      have hz_eq : z = yMinus - γc * n' := by
        dsimp only [n']; rw [mul_div_cancel₀ _ hγc.ne']; ring
      rw [hz_eq]; linarith [hyM_eq]
    rw [hB'] at hanti
    have hnn : 0 ≤ -(γd + γc) * n' :=
      by nlinarith [show 0 ≤ γd + γc by linarith]
    linarith

/-- Nonpositivity of `odeDenPlus3 K γc γd f g n 0 z` for `n > 0` and `z ≤ p_*(0+)`. -/
private theorem odeDenPlus3_zero_nonpos {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n z : ℝ} (hn : 0 < n) (hz : z ≤ limUnder (𝓝[>] 0) p) :
    odeDenPlus3 K γc γd f g n 0 z ≤ 0 := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, hγd, _⟩
  obtain ⟨_, _, _, _, hpP_le, _⟩ := odeSol_limit_props hB hp
  let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
  have hyP_eq : -(effSurvival f yPlus / f yPlus) + yPlus - g yPlus = 0 := by
    have hvP_s := odeUpperPlus_props hB
    have hB0 := (hvP_s.2.2.1 0 le_rfl).2.2
    rw [hvP_s.1, odeDenPlus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0
    linarith
  by_cases hy : z + γc * n ≤ yPlus
  · have hid : odeDenPlus3 K γc γd f g n 0 z =
        (-(effSurvival f (z + γc * n) / f (z + γc * n)) + (z + γc * n) - g (z + γc * n)) -
          (γd + γc) * n := by
      simp only [odeDenPlus3_apply, odeNumA3_apply, effY3_apply, mul_zero, add_zero]; ring
    rw [hid]
    have h1 := barrier_phiP_nonpos_of_le_yPlus hB hy
    have h2 : 0 ≤ (γd + γc) * n := mul_nonneg (by linarith) hn.le
    linarith
  · push Not at hy
    let n' := (yPlus - z) / γc
    have hn'n : n' ≤ n := (div_le_iff₀ hγc).mpr (by linarith)
    have h0n' : 0 ≤ n' := div_nonneg (by linarith [hz.trans hpP_le]) hγc.le
    have hy_eq : effY3 K γc n' 0 z = yPlus := by
      simp only [effY3_apply, mul_zero, add_zero, n']; rw [mul_div_cancel₀ _ hγc.ne']; ring
    have hanti := odeDenPlus3_antitone_fst hB hFOli (x := 0) (z := z) hn'n
      (hy_eq.symm ▸ hpP_le)
    have hB' : odeDenPlus3 K γc γd f g n' 0 z = -(γd + γc) * n' := by
      simp only [odeDenPlus3_apply, odeNumA3_apply, hy_eq]
      have hz_eq : z = yPlus - γc * n' := by
        dsimp only [n']; rw [mul_div_cancel₀ _ hγc.ne']; ring
      rw [hz_eq]; linarith [hyP_eq]
    rw [hB'] at hanti
    have hnp : -(γd + γc) * n' ≤ 0 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ γd + γc) h0n']
    linarith

end PartialsAndMonotonicity

section DiagonalNonnegativity

private lemma etaMinus3_diag_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : n < 0) :
    HasDerivAt (fun t ↦ etaMinus3 K γc γd f g t t (p t))
      (γd * effCDF f (p n + (K : ℝ) * γc * n) +
        γc * f (p n + (K : ℝ) * γc * n) * odeNumA K γc γd g n (p n)) n := by
  obtain ⟨_, _, hFd, _, hHd, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, hM, _⟩
  obtain ⟨hBne, hp_eq⟩ := hM n hn
  have hpd : HasDerivAt p (deriv p n) n :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hn.ne)).hasDerivAt
  let yFn : ℝ → ℝ := fun t ↦ p t + (K : ℝ) * γc * t
  have hy_d : HasDerivAt yFn (deriv p n + (K : ℝ) * γc) n :=
    (hpd.fun_add ((hasDerivAt_id' n).const_mul ((K : ℝ) * γc))).congr_deriv (by ring)
  have hc_d : HasDerivAt (fun t ↦ γd * t - p t) (γd - deriv p n) n :=
    (((hasDerivAt_id' n).const_mul γd).fun_sub hpd).congr_deriv (by ring)
  have h1 := (hc_d.fun_mul ((hFd (yFn n)).comp n hy_d)).fun_add ((hHd (yFn n)).comp n hy_d)
  have hfun : (fun t ↦ etaMinus3 K γc γd f g t t (p t)) =
      fun t ↦ (γd * t - p t) * effCDF f (yFn t) + ∫ u in Set.Iic (yFn t), g u * f u :=
    funext fun t ↦ by simp only [etaMinus3_apply, effY3_diag, yFn]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hid : deriv p n * odeDenMinus K γc γd f g n (p n) =
      ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) := by
    rw [hp_eq, div_mul_cancel₀ _ hBne]
  rw [odeDenMinus_def] at hid
  dsimp only [Function.comp_apply, yFn]
  have hfnz : f (p n + (K : ℝ) * γc * n) ≠ 0 := (hf_pos _).ne'
  have hid' : deriv p n * (effCDF f (p n + (K : ℝ) * γc * n) -
      f (p n + (K : ℝ) * γc * n) * odeNumA K γc γd g n (p n)) =
      f (p n + (K : ℝ) * γc * n) * (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n)) := by
    have h1 := congr_arg (· * f (p n + (K : ℝ) * γc * n)) hid
    field_simp [hfnz] at h1
    linarith
  rw [odeNumA_apply] at hid' ⊢
  linear_combination -hid'

private lemma etaPlus3_diag_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (fun t ↦ etaPlus3 K γc γd f g t t (p t))
      (-(γd * effSurvival f (p n + (K : ℝ) * γc * n)) +
        γc * f (p n + (K : ℝ) * γc * n) * odeNumA K γc γd g n (p n)) n := by
  obtain ⟨_, _, _, hFbd, _, hHbd⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  rcases isOligopolyODESol_iff.mp hp with ⟨_, hcd, _, hP⟩
  obtain ⟨hBne, hp_eq⟩ := hP n hn
  have hpd : HasDerivAt p (deriv p n) n :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hn.ne')).hasDerivAt
  let yFn : ℝ → ℝ := fun t ↦ p t + (K : ℝ) * γc * t
  have hy_d : HasDerivAt yFn (deriv p n + (K : ℝ) * γc) n :=
    (hpd.fun_add ((hasDerivAt_id' n).const_mul ((K : ℝ) * γc))).congr_deriv (by ring)
  have hc_d : HasDerivAt (fun t ↦ p t - γd * t) (deriv p n - γd) n :=
    (hpd.fun_sub ((hasDerivAt_id' n).const_mul γd)).congr_deriv (by ring)
  have h1 := (hc_d.fun_mul ((hFbd (yFn n)).comp n hy_d)).fun_sub ((hHbd (yFn n)).comp n hy_d)
  have hfun : (fun t ↦ etaPlus3 K γc γd f g t t (p t)) =
      fun t ↦ (p t - γd * t) * effSurvival f (yFn t) - ∫ u in Set.Ioi (yFn t), g u * f u :=
    funext fun t ↦ by simp only [etaPlus3_apply, effY3_diag, yFn]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hid : deriv p n * odeDenPlus K γc γd f g n (p n) =
      ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n) := by
    rw [hp_eq, div_mul_cancel₀ _ hBne]
  rw [odeDenPlus_def] at hid
  dsimp only [Function.comp_apply, yFn]
  have hfnz : f (p n + (K : ℝ) * γc * n) ≠ 0 := (hf_pos _).ne'
  have hid' : deriv p n * (-(effSurvival f (p n + (K : ℝ) * γc * n)) -
      f (p n + (K : ℝ) * γc * n) * odeNumA K γc γd g n (p n)) =
      f (p n + (K : ℝ) * γc * n) * (((K : ℝ) - 1) * γc * odeNumA K γc γd g n (p n)) := by
    have h1 := congr_arg (· * f (p n + (K : ℝ) * γc * n)) hid
    field_simp [hfnz] at h1
    linarith
  rw [odeNumA_apply] at hid' ⊢
  linear_combination -hid'

/-- Diagonal nonnegativity on `(-∞, 0)`: `0 ≤ η_-(n, n, p_*(n))` for all `n < 0`
(valid for all `γd ≥ 0` and finite or infinite `ℓ_*`). -/
private theorem etaMinus3_diag_nonneg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    {n : ℝ} (hn : n < 0) :
    0 ≤ etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, _, hCg, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _⟩
  obtain ⟨hf1_int, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).1
  have hlim_diag : Tendsto (fun t ↦ etaMinus3 K γc γd f g t t (p t)) atBot (𝓝 0) := by
    have hw_s := odeUpperMinus_props hB
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    have hz0_eq : z0 - g z0 = 0 := by
      have hA := hw_s.2.2.2.1 0
      rw [hw_s.2.1, odeNumA_apply] at hA
      simp only [mul_zero, zero_sub, add_zero] at hA
      linarith
    have henc := (odeSol_barrier_enclosure hB hp).1
    let yFn : ℝ → ℝ := fun t ↦ p t + (K : ℝ) * γc * t
    let c : ℝ := γd + (K : ℝ) * γc
    have hc_pos : 0 < c := by positivity
    have hy_bnd : ∀ t < 0, c * (-t) ≤ Cg * (z0 - yFn t) := fun t ht ↦ by
      let yw := odeUpperMinus K γc γd g t + (K : ℝ) * γc * t
      have hyw_le : yw ≤ z0 := hw_s.2.2.2.2.1 t ht.le
      have hyw_eq : yw - g yw = c * t := by
        have hA := hw_s.2.2.2.1 t; rw [odeNumA_apply] at hA; dsimp only [yw, c]; linarith
      have hg_diff := hg_cd.differentiable one_ne_zero
      have hmvt : (z0 - g z0) - (yw - g yw) ≤ Cg * (z0 - yw) := by
        have hd (y : ℝ) : HasDerivAt (fun u ↦ Cg * u - (u - g u)) (Cg - (1 - deriv g y)) y :=
          (((hasDerivAt_id' y).const_mul Cg).fun_sub
            ((hasDerivAt_id' y).fun_sub (hg_diff y).hasDerivAt)).congr_deriv (by ring)
        have hc : ContinuousOn (fun u ↦ Cg * u - (u - g u)) (Icc yw z0) :=
          ((continuous_const.mul continuous_id).sub
            (continuous_id.sub hg_cd.continuous)).continuousOn
        have h1 := le_of_hasDerivAt_nonneg_Ioo hyw_le hc (fun u _ ↦ hd u)
          fun u _ ↦ sub_nonneg.mpr (hg_bnd u).2
        change Cg * yw - (yw - g yw) ≤ Cg * z0 - (z0 - g z0) at h1
        linarith
      have hy_lt : yFn t < yw := by dsimp only [yFn, yw]; linarith [(henc t ht).1, (henc t ht).2]
      rw [hz0_eq, hyw_eq] at hmvt
      nlinarith
    have hy_bot : Tendsto yFn atBot atBot := by
      refine tendsto_atBot_mono' atBot ((eventually_lt_atBot (0 : ℝ)).mono fun t ht ↦ by
        have := hy_bnd t ht
        have : yFn t ≤ z0 + (c / Cg) * t := by
          have := (div_le_iff₀ hCg).mpr (by linarith : c * (-t) ≤ (z0 - yFn t) * Cg)
          linarith [show (c * -t) / Cg = -(c / Cg * t) by ring]
        exact this) ?_
      exact tendsto_const_add_atBot z0 (tendsto_id.const_mul_atBot (div_pos hc_pos hCg))
    have hF_lim : Tendsto (fun t ↦ effCDF f (yFn t)) atBot (𝓝 0) :=
      ((tendsto_setIntegral_Iic_atBot hf_int).comp hy_bot).congr fun t ↦ (effCDF_def f _).symm
    have hyF_lim : Tendsto (fun t ↦ |yFn t| * effCDF f (yFn t)) atBot (𝓝 0) :=
      (tendsto_abs_mul_effCDF_atBot hf_pos hf_int hf1_int).comp hy_bot
    have hH_lim : Tendsto (fun t ↦ ∫ u in Set.Iic (yFn t), g u * f u) atBot (𝓝 0) :=
      (tendsto_setIntegral_Iic_atBot hgf_int).comp hy_bot
    have h1_lim : Tendsto (fun t ↦ (γd * t - p t) * effCDF f (yFn t)) atBot (𝓝 0) := by
      have hsum : Tendsto (fun t ↦ Cg * |z0| * effCDF f (yFn t) +
          (Cg + 1) * (|yFn t| * effCDF f (yFn t))) atBot (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (hF_lim.const_mul (Cg * |z0|)).add (hyF_lim.const_mul (Cg + 1))
      refine squeeze_zero_norm' ?_ hsum
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_pos _).le]
      have hbd1 := hy_bnd t ht
      have ht_abs : c * |t| ≤ Cg * (|z0| + |yFn t|) := by
        rw [abs_of_neg ht]
        nlinarith [le_abs_self z0, neg_le_abs (yFn t)]
      have hcoef : |γd * t - p t| ≤ Cg * |z0| + (Cg + 1) * |yFn t| := by
        have heq : γd * t - p t = c * t - yFn t := by dsimp [c, yFn]; ring
        rw [heq]
        calc |c * t - yFn t| ≤ |c * t| + |yFn t| := abs_sub _ _
          _ = c * |t| + |yFn t| := by rw [abs_mul, abs_of_pos hc_pos]
          _ ≤ Cg * (|z0| + |yFn t|) + |yFn t| := add_le_add ht_abs le_rfl
          _ = Cg * |z0| + (Cg + 1) * |yFn t| := by ring
      calc |γd * t - p t| * effCDF f (yFn t)
          ≤ (Cg * |z0| + (Cg + 1) * |yFn t|) * effCDF f (yFn t) :=
            mul_le_mul_of_nonneg_right hcoef (hF_pos _).le
        _ = Cg * |z0| * effCDF f (yFn t) + (Cg + 1) * (|yFn t| * effCDF f (yFn t)) := by ring
    simpa only [etaMinus3_apply, effY3_diag, add_zero] using h1_lim.add hH_lim
  refine le_of_tendsto hlim_diag ((eventually_le_atBot n).mono fun m hm ↦ ?_)
  have hd : ∀ t ∈ Icc m n, HasDerivAt (fun x ↦ etaMinus3 K γc γd f g x x (p x))
      (γd * effCDF f (p t + (K : ℝ) * γc * t) +
        γc * f (p t + (K : ℝ) * γc * t) * odeNumA K γc γd g t (p t)) t :=
    fun t ht ↦ etaMinus3_diag_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp
      (ht.2.trans_lt hn)
  exact le_of_hasDerivAt_nonneg_Ioo hm
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht)) fun t ht ↦ add_nonneg
      (mul_nonneg hγd (hF_pos _).le) (mul_nonneg (mul_nonneg hγc.le (hf_pos _).le)
        (hap t (ht.2.trans hn)).2.1)

/-- Diagonal nonnegativity on `(0, ∞)`: `0 ≤ η_+(n, n, p_*(n))` for all `n > 0`
(valid for all `γd ≥ 0` and finite or infinite `r_*`). -/
private theorem etaPlus3_diag_nonneg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    {n : ℝ} (hn : 0 < n) :
    0 ≤ etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, _, hCg, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _⟩
  obtain ⟨hf1_int, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).2.1
  have hlim_diag : Tendsto (fun t ↦ etaPlus3 K γc γd f g t t (p t)) atTop (𝓝 0) := by
    have hw_s := odeUpperMinus_props hB
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    have hz0_eq : z0 - g z0 = 0 := by
      have hA := hw_s.2.2.2.1 0
      rw [hw_s.2.1, odeNumA_apply] at hA
      simp only [mul_zero, zero_sub, add_zero] at hA
      linarith
    have henc := (odeSol_barrier_enclosure hB hp).2.1
    let yFn : ℝ → ℝ := fun t ↦ p t + (K : ℝ) * γc * t
    let c : ℝ := γd + (K : ℝ) * γc
    have hc_pos : 0 < c := by positivity
    have hy_bnd : ∀ t > 0, c * t ≤ Cg * (yFn t - z0) := fun t ht ↦ by
      let yw := odeLowerPlus K γc γd g t + (K : ℝ) * γc * t
      have hyw_ge : z0 ≤ yw := by
        have := hw_s.2.2.2.2.2.1 t ht.le
        rw [← hw_s.1] at this
        exact this
      have hyw_eq : yw - g yw = c * t := by
        have hA := hw_s.2.2.2.1 t; rw [← hw_s.1, odeNumA_apply] at hA; dsimp only [yw, c]; linarith
      have hg_diff := hg_cd.differentiable one_ne_zero
      have hmvt : (yw - g yw) - (z0 - g z0) ≤ Cg * (yw - z0) := by
        have hd (y : ℝ) : HasDerivAt (fun u ↦ Cg * u - (u - g u)) (Cg - (1 - deriv g y)) y :=
          (((hasDerivAt_id' y).const_mul Cg).fun_sub
            ((hasDerivAt_id' y).fun_sub (hg_diff y).hasDerivAt)).congr_deriv (by ring)
        have hc : ContinuousOn (fun u ↦ Cg * u - (u - g u)) (Icc z0 yw) :=
          ((continuous_const.mul continuous_id).sub
            (continuous_id.sub hg_cd.continuous)).continuousOn
        have h1 := le_of_hasDerivAt_nonneg_Ioo hyw_ge hc (fun u _ ↦ hd u)
          fun u _ ↦ sub_nonneg.mpr (hg_bnd u).2
        change Cg * z0 - (z0 - g z0) ≤ Cg * yw - (yw - g yw) at h1
        linarith
      have hy_gt : yw < yFn t := by dsimp only [yFn, yw]; linarith [(henc t ht).1]
      rw [hz0_eq, hyw_eq] at hmvt
      nlinarith
    have hy_top : Tendsto yFn atTop atTop := by
      refine tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        have := hy_bnd t ht
        have : z0 + (c / Cg) * t ≤ yFn t := by
          have := (div_le_iff₀ hCg).mpr (by linarith : c * t ≤ (yFn t - z0) * Cg)
          linarith [show (c * t) / Cg = (c / Cg) * t by ring]
        exact this) ?_
      exact tendsto_const_add_atTop z0 (tendsto_id.const_mul_atTop (div_pos hc_pos hCg))
    have hFb_lim : Tendsto (fun t ↦ effSurvival f (yFn t)) atTop (𝓝 0) :=
      ((tendsto_setIntegral_Ioi_atTop hf_int).comp hy_top).congr fun t ↦ (effSurvival_def f _).symm
    have hyFb_lim : Tendsto (fun t ↦ |yFn t| * effSurvival f (yFn t)) atTop (𝓝 0) :=
      (tendsto_abs_mul_effSurvival_atTop hf_pos hf_int hf1_int).comp hy_top
    have hH_lim : Tendsto (fun t ↦ ∫ u in Set.Ioi (yFn t), g u * f u) atTop (𝓝 0) :=
      (tendsto_setIntegral_Ioi_atTop hgf_int).comp hy_top
    have h1_lim : Tendsto (fun t ↦ (p t - γd * t) * effSurvival f (yFn t)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun t ↦ Cg * |z0| * effSurvival f (yFn t) +
          (Cg + 1) * (|yFn t| * effSurvival f (yFn t))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          (hFb_lim.const_mul (Cg * |z0|)).add (hyFb_lim.const_mul (Cg + 1))
      refine squeeze_zero_norm' ?_ hsum
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hFb_pos _).le]
      have ht_abs : c * |t| ≤ Cg * (|z0| + |yFn t|) := by
        rw [abs_of_pos ht]
        nlinarith [hy_bnd t ht, neg_le_abs z0, le_abs_self (yFn t)]
      have hcoef : |p t - γd * t| ≤ Cg * |z0| + (Cg + 1) * |yFn t| := by
        have heq : p t - γd * t = yFn t - c * t := by dsimp [c, yFn]; ring
        rw [heq]
        calc |yFn t - c * t| ≤ |yFn t| + |c * t| := abs_sub _ _
          _ = c * |t| + |yFn t| := by rw [abs_mul, abs_of_pos hc_pos, add_comm]
          _ ≤ Cg * (|z0| + |yFn t|) + |yFn t| := add_le_add ht_abs le_rfl
          _ = Cg * |z0| + (Cg + 1) * |yFn t| := by ring
      calc |p t - γd * t| * effSurvival f (yFn t)
          ≤ (Cg * |z0| + (Cg + 1) * |yFn t|) * effSurvival f (yFn t) :=
            mul_le_mul_of_nonneg_right hcoef (hFb_pos _).le
        _ = Cg * |z0| * effSurvival f (yFn t) + (Cg + 1) * (|yFn t| * effSurvival f (yFn t)) := by
            ring
    simpa only [etaPlus3_apply, effY3_diag, sub_zero] using h1_lim.sub hH_lim
  refine le_of_tendsto hlim_diag ((eventually_ge_atTop n).mono fun m hm ↦ ?_)
  have hd : ∀ t ∈ Icc n m, HasDerivAt (fun x ↦ etaPlus3 K γc γd f g x x (p x))
      (-(γd * effSurvival f (p t + (K : ℝ) * γc * t)) +
        γc * f (p t + (K : ℝ) * γc * t) * odeNumA K γc γd g t (p t)) t :=
    fun t ht ↦ etaPlus3_diag_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp
      (hn.trans_le ht.1)
  exact ge_of_hasDerivAt_nonpos_Ioo hm
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hd t (Ioo_subset_Icc_self ht)) fun t ht ↦ by
      have hA := (hap t (hn.trans ht.1)).2.1
      have h1 : -(γd * effSurvival f (p t + (K : ℝ) * γc * t)) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg hγd (hFb_pos _).le)
      have h2 : γc * f (p t + (K : ℝ) * γc * t) * odeNumA K γc γd g t (p t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγc.le (hf_pos _).le) hA
      linarith

end DiagonalNonnegativity

section PointwiseOptimality

private lemma etaMinus3_xi_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) (n : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (fun t ↦ etaMinus3 K γc γd f g n t (p t))
      (f (effY3 K γc n ξ (p ξ)) * (((K : ℝ) - 1) * γc * odeNumA3 K γc γd g n ξ (p ξ) -
        deriv p ξ * odeDenMinus3 K γc γd f g n ξ (p ξ))) ξ := by
  obtain ⟨_, _, hFd, _, hHd, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  have hcd := (isOligopolyODESol_iff.mp hp).2.1
  have hpd : HasDerivAt p (deriv p ξ) ξ :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hξ)).hasDerivAt
  let yFn : ℝ → ℝ := fun t ↦ effY3 K γc n t (p t)
  have hy_d : HasDerivAt yFn (deriv p ξ + γc * ((K : ℝ) - 1)) ξ := by
    have h1 := (hpd.add_const (γc * n)).fun_add
      ((hasDerivAt_id' ξ).const_mul (γc * ((K : ℝ) - 1)))
    exact ((show yFn = fun t ↦ p t + γc * n + γc * ((K : ℝ) - 1) * t from
      funext fun _ ↦ by simp only [yFn, effY3_apply]).symm ▸ h1).congr_deriv (by ring)
  have hc_d : HasDerivAt (fun t ↦ γd * n - p t) (-deriv p ξ) ξ :=
    ((hasDerivAt_const ξ (γd * n)).fun_sub hpd).congr_deriv (by ring)
  have h1 := (hc_d.fun_mul ((hFd (yFn ξ)).comp ξ hy_d)).fun_add ((hHd (yFn ξ)).comp ξ hy_d)
  have hfun : (fun t ↦ etaMinus3 K γc γd f g n t (p t)) =
      fun t ↦ (γd * n - p t) * effCDF f (yFn t) + ∫ u in Set.Iic (yFn t), g u * f u :=
    funext fun t ↦ by simp only [etaMinus3_apply, yFn]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hfnz : f (effY3 K γc n ξ (p ξ)) ≠ 0 := (hf_pos _).ne'
  dsimp only [Function.comp_apply, yFn]
  simp only [odeDenMinus3_apply, odeNumA3_apply]
  field_simp [hfnz]; ring

private lemma etaPlus3_xi_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) (n : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt (fun t ↦ etaPlus3 K γc γd f g n t (p t))
      (f (effY3 K γc n ξ (p ξ)) * (((K : ℝ) - 1) * γc * odeNumA3 K γc γd g n ξ (p ξ) -
        deriv p ξ * odeDenPlus3 K γc γd f g n ξ (p ξ))) ξ := by
  obtain ⟨_, _, _, hFbd, _, hHbd⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  have hcd := (isOligopolyODESol_iff.mp hp).2.1
  have hpd : HasDerivAt p (deriv p ξ) ξ :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (isOpen_compl_singleton.mem_nhds hξ)).hasDerivAt
  let yFn : ℝ → ℝ := fun t ↦ effY3 K γc n t (p t)
  have hy_d : HasDerivAt yFn (deriv p ξ + γc * ((K : ℝ) - 1)) ξ := by
    have h1 := (hpd.add_const (γc * n)).fun_add
      ((hasDerivAt_id' ξ).const_mul (γc * ((K : ℝ) - 1)))
    exact ((show yFn = fun t ↦ p t + γc * n + γc * ((K : ℝ) - 1) * t from
      funext fun _ ↦ by simp only [yFn, effY3_apply]).symm ▸ h1).congr_deriv (by ring)
  have hc_d : HasDerivAt (fun t ↦ p t - γd * n) (deriv p ξ) ξ :=
    hpd.sub_const (γd * n)
  have h1 := (hc_d.fun_mul ((hFbd (yFn ξ)).comp ξ hy_d)).fun_sub ((hHbd (yFn ξ)).comp ξ hy_d)
  have hfun : (fun t ↦ etaPlus3 K γc γd f g n t (p t)) =
      fun t ↦ (p t - γd * n) * effSurvival f (yFn t) - ∫ u in Set.Ioi (yFn t), g u * f u :=
    funext fun t ↦ by simp only [etaPlus3_apply, yFn]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hfnz : f (effY3 K γc n ξ (p ξ)) ≠ 0 := (hf_pos _).ne'
  dsimp only [Function.comp_apply, yFn]
  simp only [odeDenPlus3_apply, odeNumA3_apply]
  field_simp [hfnz]; ring

private lemma cont_eff_and_gf_int {f g : ℝ → ℝ} (hG : AssG g) (hf_pos : ∀ y, 0 < f y)
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    Continuous (effCDF f) ∧ Continuous (effSurvival f) ∧
      Continuous (fun y ↦ ∫ u in Set.Iic y, g u * f u) ∧
      Continuous (fun y ↦ ∫ u in Set.Ioi y, g u * f u) := by
  obtain ⟨_, _, hFd, hFbd, hHd, hHbd⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  exact ⟨continuous_iff_continuousAt.mpr fun y ↦ (hFd y).continuousAt,
    continuous_iff_continuousAt.mpr fun y ↦ (hFbd y).continuousAt,
    continuous_iff_continuousAt.mpr fun y ↦ (hHd y).continuousAt,
    continuous_iff_continuousAt.mpr fun y ↦ (hHbd y).continuousAt⟩

private lemma etaMinus3_zero_z_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (n u : ℝ) :
    HasDerivAt (fun z ↦ etaMinus3 K γc γd f g n 0 z)
      (-(f (u + γc * n) * odeDenMinus3 K γc γd f g n 0 u)) u := by
  obtain ⟨_, _, hFd, _, hHd, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  have hy : HasDerivAt (fun z ↦ z + γc * n) 1 u := (hasDerivAt_id' u).add_const (γc * n)
  have hc : HasDerivAt (fun z ↦ γd * n - z) (-1) u :=
    ((hasDerivAt_const u (γd * n)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
  have h1 := (hc.fun_mul ((hFd (u + γc * n)).comp u hy)).fun_add ((hHd (u + γc * n)).comp u hy)
  have hfun : (fun z ↦ etaMinus3 K γc γd f g n 0 z) =
      fun z ↦ (γd * n - z) * effCDF f (z + γc * n) + ∫ s in Set.Iic (z + γc * n), g s * f s :=
    funext fun z ↦ by simp only [etaMinus3_apply, effY3_apply, mul_zero, add_zero]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hfnz : f (u + γc * n) ≠ 0 := (hf_pos _).ne'
  dsimp only [Function.comp_apply]
  simp only [odeDenMinus3_apply, odeNumA3_apply, effY3_apply, mul_zero, add_zero]
  field_simp [hfnz]; ring

private lemma etaPlus3_zero_z_hasDerivAt {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (n u : ℝ) :
    HasDerivAt (fun z ↦ etaPlus3 K γc γd f g n 0 z)
      (-(f (u + γc * n) * odeDenPlus3 K γc γd f g n 0 u)) u := by
  obtain ⟨_, _, _, hFbd, _, hHbd⟩ := eff_pos_deriv_pt hG hf_pos hf_cont hf_int hf2_int
  have hy : HasDerivAt (fun z ↦ z + γc * n) 1 u := (hasDerivAt_id' u).add_const (γc * n)
  have hc : HasDerivAt (fun z ↦ z - γd * n) 1 u := (hasDerivAt_id' u).sub_const (γd * n)
  have h1 := (hc.fun_mul ((hFbd (u + γc * n)).comp u hy)).fun_sub ((hHbd (u + γc * n)).comp u hy)
  have hfun : (fun z ↦ etaPlus3 K γc γd f g n 0 z) =
      fun z ↦ (z - γd * n) * effSurvival f (z + γc * n) -
        ∫ s in Set.Ioi (z + γc * n), g s * f s :=
    funext fun z ↦ by simp only [etaPlus3_apply, effY3_apply, mul_zero, add_zero]
  rw [hfun]
  refine h1.congr_deriv ?_
  have hfnz : f (u + γc * n) ≠ 0 := (hf_pos _).ne'
  dsimp only [Function.comp_apply]
  simp only [odeDenPlus3_apply, odeNumA3_apply, effY3_apply, mul_zero, add_zero]
  field_simp [hfnz]; ring

/-- Pointwise optimality for `η_-` on the left half-line (`n < 0`, `ξ < 0`). -/
private theorem etaMinus3_le_diag_of_neg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n ξ : ℝ} (hn : n < 0) (hξ : ξ < 0) :
    etaMinus3 K γc γd f g n ξ (p ξ) ≤ etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, _, _, _, _, hp_lt, _⟩ := odeSol_limit_props hB hp
  obtain ⟨_, _, hp_dpos, _⟩ := odeSol_barrier_enclosure hB hp
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).1
  have hcd := (isOligopolyODESol_iff.mp hp).2.1
  have hm := (isOligopolyODESol_iff.mp hp).2.2.1
  have hK1 : 0 ≤ ((K : ℝ) - 1) * γc := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hd (t : ℝ) (ht : t < 0) :=
    etaMinus3_xi_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp n ht.ne
  rcases le_or_gt ξ n with hξn | hnξ
  · refine le_of_hasDerivAt_nonneg_Ioo hξn
      (fun t ht ↦ (hd t (ht.2.trans_lt hn)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (ht.2.trans hn)) fun t ht ↦ ?_
    have ht0 : t < 0 := ht.2.trans hn
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne
    have hA : odeNumA K γc γd g t (p t) ≤ odeNumA3 K γc γd g n t (p t) := by
      simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) ht.2.le
    have hy_le : effY3 K γc n t (p t) ≤ limUnder (𝓝[<] 0) p := by
      simp only [effY3_apply]
      nlinarith [hp_lt t ht0, mul_neg_of_pos_of_neg hγc hn,
        mul_nonpos_of_nonneg_of_nonpos hK1 ht0.le]
    have hB_le : odeDenMinus3 K γc γd f g n t (p t) ≤ odeDenMinus K γc γd f g t (p t) := by
      simpa only [odeDenMinus3_diag] using odeDenMinus3_antitone_fst hB hFOli ht.2.le hy_le
    have hp_eq : deriv p t * odeDenMinus K γc γd f g t (p t) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g t (p t) := by
      rw [(hm t ht0).2, div_mul_cancel₀ _ (hm t ht0).1]
    have hmul_B := mul_le_mul_of_nonneg_left hB_le hp_d.le
    have hmul_A := mul_le_mul_of_nonneg_left hA hK1
    exact mul_nonneg (hf_pos _).le (by linarith)
  · refine ge_of_hasDerivAt_nonpos_Ioo hnξ.le
      (fun t ht ↦ (hd t (ht.2.trans_lt hξ)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (ht.2.trans hξ)) fun t ht ↦ ?_
    have ht0 : t < 0 := ht.2.trans hξ
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne
    have hA : odeNumA3 K γc γd g n t (p t) ≤ odeNumA K γc γd g t (p t) := by
      simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) ht.1.le
    have hy_le : effY3 K γc t t (p t) ≤ limUnder (𝓝[<] 0) p := by
      simp only [effY3_diag]
      nlinarith [hp_lt t ht0, mul_neg_of_pos_of_neg hγc ht0,
        show (0 : ℝ) < (K : ℝ) * γc by positivity]
    have hB_le : odeDenMinus K γc γd f g t (p t) ≤ odeDenMinus3 K γc γd f g n t (p t) := by
      simpa only [odeDenMinus3_diag] using odeDenMinus3_antitone_fst hB hFOli ht.1.le hy_le
    have hp_eq : deriv p t * odeDenMinus K γc γd f g t (p t) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g t (p t) := by
      rw [(hm t ht0).2, div_mul_cancel₀ _ (hm t ht0).1]
    have hmul_B := mul_le_mul_of_nonneg_left hB_le hp_d.le
    have hmul_A := mul_le_mul_of_nonneg_left hA hK1
    exact mul_nonpos_of_nonneg_of_nonpos (hf_pos _).le (by linarith)

/-- Pointwise optimality for `η_-` at `x = 0` (`n < 0`, `p_*(0-) ≤ z`). -/
private theorem etaMinus3_zero_le_diag {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n z : ℝ} (hn : n < 0) (hz : limUnder (𝓝[<] 0) p ≤ z) :
    etaMinus3 K γc γd f g n 0 z ≤ etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨h0M, _⟩ := odeSol_limit_props hB hp
  obtain ⟨hFc, _, hHc, _⟩ := cont_eff_and_gf_int hG hf_pos hf_cd.continuous hf_int hf2_int
  have hz_le : etaMinus3 K γc γd f g n 0 z ≤ etaMinus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p) := by
    refine ge_of_hasDerivAt_nonpos_Ioo hz
      (fun u _ ↦ (etaMinus3_zero_z_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int n
        u).continuousAt.continuousWithinAt)
      (fun u _ ↦ etaMinus3_zero_z_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int n u)
      fun u hu ↦ neg_nonpos.mpr (mul_nonneg (hf_pos _).le
        (odeDenMinus3_zero_nonneg hB hp hFOli hn hu.1.le))
  have hlim : Tendsto (fun t ↦ etaMinus3 K γc γd f g n t (p t)) (𝓝[<] 0)
      (𝓝 (etaMinus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p))) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hy : Tendsto (fun t ↦ effY3 K γc n t (p t)) (𝓝[<] 0)
        (𝓝 (effY3 K γc n 0 (limUnder (𝓝[<] 0) p))) := by
      simp only [effY3_apply]
      exact (h0M.add tendsto_const_nhds).add (tendsto_const_nhds.mul ht0)
    simp only [etaMinus3_apply]
    exact ((tendsto_const_nhds.sub h0M).mul (hFc.continuousAt.tendsto.comp hy)).add
      (hHc.continuousAt.tendsto.comp hy)
  have h0_le : etaMinus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p) ≤
      etaMinus3 K γc γd f g n n (p n) :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦
      etaMinus3_le_diag_of_neg hB hG hf2_int hp hFOli hn ht)
  exact hz_le.trans h0_le

/-- Pointwise optimality for `η_-` on the opposite half-line (`n < 0 < ξ`). -/
private theorem etaMinus3_le_diag_of_pos {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n ξ : ℝ} (hn : n < 0) (hξ : 0 < ξ) :
    etaMinus3 K γc γd f g n ξ (p ξ) ≤ etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, h0P, h0le, _⟩ := odeSol_limit_props hB hp
  obtain ⟨_, _, hp_dpos, _⟩ := odeSol_barrier_enclosure hB hp
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨hFc, _, hHc, _⟩ := cont_eff_and_gf_int hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).2.1
  have hK1 : 0 ≤ ((K : ℝ) - 1) * γc := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hd (t : ℝ) (ht : 0 < t) :=
    etaMinus3_xi_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp n ht.ne'
  have hanti : ∀ s ∈ Ioo 0 ξ,
      etaMinus3 K γc γd f g n ξ (p ξ) ≤ etaMinus3 K γc γd f g n s (p s) := fun s hs ↦ by
    refine ge_of_hasDerivAt_nonpos_Ioo hs.2.le
      (fun t ht ↦ (hd t (hs.1.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (hs.1.trans ht.1)) fun t ht ↦ ?_
    have ht0 : 0 < t := hs.1.trans ht.1
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne'
    have hA_le : odeNumA3 K γc γd g n t (p t) ≤ 0 := by
      have h1 : odeNumA3 K γc γd g n t (p t) ≤ odeNumA K γc γd g t (p t) := by
        simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) (hn.trans ht0).le
      exact h1.trans (hap t ht0).2.1
    have hB_pos : 0 < odeDenMinus3 K γc γd f g n t (p t) := by
      rw [odeDenMinus3_apply]
      have hdiv : 0 < effCDF f (effY3 K γc n t (p t)) / f (effY3 K γc n t (p t)) :=
        div_pos (hF_pos _) (hf_pos _)
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (hf_pos _).le (sub_nonpos.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hK1 hA_le).trans (mul_nonneg hp_d.le hB_pos.le)))
  have hlim : Tendsto (fun t ↦ etaMinus3 K γc γd f g n t (p t)) (𝓝[>] 0)
      (𝓝 (etaMinus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p))) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hy : Tendsto (fun t ↦ effY3 K γc n t (p t)) (𝓝[>] 0)
        (𝓝 (effY3 K γc n 0 (limUnder (𝓝[>] 0) p))) := by
      simp only [effY3_apply]
      exact (h0P.add tendsto_const_nhds).add (tendsto_const_nhds.mul ht0)
    simp only [etaMinus3_apply]
    exact ((tendsto_const_nhds.sub h0P).mul (hFc.continuousAt.tendsto.comp hy)).add
      (hHc.continuousAt.tendsto.comp hy)
  have hle_0P : etaMinus3 K γc γd f g n ξ (p ξ) ≤
      etaMinus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p) :=
    ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hξ) fun s hs ↦ hanti s hs)
  exact hle_0P.trans (etaMinus3_zero_le_diag hB hG hf2_int hp hFOli hn h0le)

/-- Truncation bound for `η_-` when `deriv P₁ n ≥ r_*` (`r_* < ⊤`, `n < 0`). -/
private theorem etaMinus3_rlim_le_diag {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n : ℝ} (hn : n < 0)
    (hr : sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0) < ⊤) :
    (γd * n - (sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0)).toReal) * (∫ u, f u) +
        ∫ u, g u * f u ≤
      etaMinus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨_, _, _, _, _, _, hp_gt⟩ := odeSol_limit_props hB hp
  let rStar := sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0)
  have hr_ne_bot : rStar ≠ ⊥ :=
    ((EReal.bot_lt_coe (p 1)).trans_le
      (le_sSup (s := (fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0) ⟨1, mem_Ioi.mpr zero_lt_one, rfl⟩)).ne'
  have hr_coe : ((rStar.toReal : ℝ) : EReal) = rStar := EReal.coe_toReal hr.ne hr_ne_bot
  have hsm := (isOligopolyODESol_iff.mp hp).1
  have hp_lim : Tendsto p atTop (𝓝 rStar.toReal) := by
    rw [← EReal.tendsto_coe, hr_coe]
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [lt_sSup_iff] at ha; obtain ⟨_, ⟨t₀, ht₀, rfl⟩, at₀⟩ := ha
      exact (eventually_ge_atTop t₀).mono fun t ht ↦ at₀.trans_le
        (EReal.coe_le_coe_iff.mpr (hsm.monotoneOn ht₀.ne' (ht₀.trans_le ht).ne' ht))
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
        (le_sSup (s := (fun u : ℝ ↦ (p u : EReal)) '' Set.Ioi 0) ⟨t, ht, rfl⟩).trans_lt hb
  have hK1 : 0 < γc * ((K : ℝ) - 1) := by
    have : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
    nlinarith
  have hy_top : Tendsto (fun t ↦ effY3 K γc n t (p t)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      (tendsto_const_add_atTop (limUnder (𝓝[>] 0) p + γc * n)
        (tendsto_id.const_mul_atTop hK1))
    simp only [effY3_apply]
    dsimp only [Function.comp_apply, id_eq]
    linarith [hp_gt t ht]
  have hlim : Tendsto (fun t ↦ etaMinus3 K γc γd f g n t (p t)) atTop
      (𝓝 ((γd * n - rStar.toReal) * (∫ u, f u) + ∫ u, g u * f u)) := by
    simp only [etaMinus3_apply]
    have hF_lim : Tendsto (fun t ↦ effCDF f (effY3 K γc n t (p t))) atTop (𝓝 (∫ u, f u)) :=
      ((tendsto_setIntegral_Iic_atTop hf_int).comp hy_top).congr fun t ↦ (effCDF_def f _).symm
    have hH_lim : Tendsto (fun t ↦ ∫ u in Set.Iic (effY3 K γc n t (p t)), g u * f u) atTop
        (𝓝 (∫ u, g u * f u)) := (tendsto_setIntegral_Iic_atTop hgf_int).comp hy_top
    exact ((tendsto_const_nhds.sub hp_lim).mul hF_lim).add hH_lim
  exact le_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
    etaMinus3_le_diag_of_pos hB hG hf2_int hp hFOli hn ht)

/-- Pointwise optimality for `η_+` on the right half-line (`0 < n`, `0 < ξ`). -/
private theorem etaPlus3_le_diag_of_pos {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n ξ : ℝ} (hn : 0 < n) (hξ : 0 < ξ) :
    etaPlus3 K γc γd f g n ξ (p ξ) ≤ etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, _, _, _, _, _, hp_gt⟩ := odeSol_limit_props hB hp
  obtain ⟨_, _, hp_dpos, _⟩ := odeSol_barrier_enclosure hB hp
  have hP := (isOligopolyODESol_iff.mp hp).2.2.2
  have hK1 : 0 ≤ ((K : ℝ) - 1) * γc := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hd (t : ℝ) (ht : 0 < t) :=
    etaPlus3_xi_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp n ht.ne'
  rcases le_or_gt ξ n with hξn | hnξ
  · refine le_of_hasDerivAt_nonneg_Ioo hξn
      (fun t ht ↦ (hd t (hξ.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (hξ.trans ht.1)) fun t ht ↦ ?_
    have ht0 : 0 < t := hξ.trans ht.1
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne'
    have hA : odeNumA K γc γd g t (p t) ≤ odeNumA3 K γc γd g n t (p t) := by
      simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) ht.2.le
    have hy_ge : limUnder (𝓝[>] 0) p ≤ effY3 K γc t t (p t) := by
      simp only [effY3_diag]
      nlinarith [hp_gt t ht0, show (0 : ℝ) < (K : ℝ) * γc by positivity]
    have hB_le : odeDenPlus3 K γc γd f g n t (p t) ≤ odeDenPlus K γc γd f g t (p t) := by
      simpa only [odeDenPlus3_diag] using odeDenPlus3_antitone_fst hB hFOli ht.2.le hy_ge
    have hp_eq : deriv p t * odeDenPlus K γc γd f g t (p t) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g t (p t) := by
      rw [(hP t ht0).2, div_mul_cancel₀ _ (hP t ht0).1]
    have hmul_B := mul_le_mul_of_nonneg_left hB_le hp_d.le
    have hmul_A := mul_le_mul_of_nonneg_left hA hK1
    exact mul_nonneg (hf_pos _).le (by linarith)
  · refine ge_of_hasDerivAt_nonpos_Ioo hnξ.le
      (fun t ht ↦ (hd t (hn.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (hn.trans ht.1)) fun t ht ↦ ?_
    have ht0 : 0 < t := hn.trans ht.1
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne'
    have hA : odeNumA3 K γc γd g n t (p t) ≤ odeNumA K γc γd g t (p t) := by
      simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) ht.1.le
    have hy_ge : limUnder (𝓝[>] 0) p ≤ effY3 K γc n t (p t) := by
      simp only [effY3_apply]
      nlinarith [hp_gt t ht0, mul_pos hγc hn, mul_nonneg hK1 ht0.le]
    have hB_le : odeDenPlus K γc γd f g t (p t) ≤ odeDenPlus3 K γc γd f g n t (p t) := by
      simpa only [odeDenPlus3_diag] using odeDenPlus3_antitone_fst hB hFOli ht.1.le hy_ge
    have hp_eq : deriv p t * odeDenPlus K γc γd f g t (p t) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g t (p t) := by
      rw [(hP t ht0).2, div_mul_cancel₀ _ (hP t ht0).1]
    have hmul_B := mul_le_mul_of_nonneg_left hB_le hp_d.le
    have hmul_A := mul_le_mul_of_nonneg_left hA hK1
    exact mul_nonpos_of_nonneg_of_nonpos (hf_pos _).le (by linarith)

/-- Pointwise optimality for `η_+` at `x = 0` (`0 < n`, `z ≤ p_*(0+)`). -/
private theorem etaPlus3_zero_le_diag {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n z : ℝ} (hn : 0 < n) (hz : z ≤ limUnder (𝓝[>] 0) p) :
    etaPlus3 K γc γd f g n 0 z ≤ etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, h0P, _⟩ := odeSol_limit_props hB hp
  obtain ⟨_, hFbc, _, hHbc⟩ := cont_eff_and_gf_int hG hf_pos hf_cd.continuous hf_int hf2_int
  have hz_le : etaPlus3 K γc γd f g n 0 z ≤ etaPlus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p) := by
    refine le_of_hasDerivAt_nonneg_Ioo hz
      (fun u _ ↦ (etaPlus3_zero_z_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int n
        u).continuousAt.continuousWithinAt)
      (fun u _ ↦ etaPlus3_zero_z_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int n u)
      fun u hu ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hf_pos _).le
        (odeDenPlus3_zero_nonpos hB hp hFOli hn hu.2.le))
  have hlim : Tendsto (fun t ↦ etaPlus3 K γc γd f g n t (p t)) (𝓝[>] 0)
      (𝓝 (etaPlus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p))) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hy : Tendsto (fun t ↦ effY3 K γc n t (p t)) (𝓝[>] 0)
        (𝓝 (effY3 K γc n 0 (limUnder (𝓝[>] 0) p))) := by
      simp only [effY3_apply]
      exact (h0P.add tendsto_const_nhds).add (tendsto_const_nhds.mul ht0)
    simp only [etaPlus3_apply]
    exact ((h0P.sub tendsto_const_nhds).mul (hFbc.continuousAt.tendsto.comp hy)).sub
      (hHbc.continuousAt.tendsto.comp hy)
  have h0_le : etaPlus3 K γc γd f g n 0 (limUnder (𝓝[>] 0) p) ≤
      etaPlus3 K γc γd f g n n (p n) :=
    le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦
      etaPlus3_le_diag_of_pos hB hG hf2_int hp hFOli hn ht)
  exact hz_le.trans h0_le

/-- Pointwise optimality for `η_+` on the opposite half-line (`ξ < 0 < n`). -/
private theorem etaPlus3_le_diag_of_neg {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n ξ : ℝ} (hn : 0 < n) (hξ : ξ < 0) :
    etaPlus3 K γc γd f g n ξ (p ξ) ≤ etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨h0M, _, h0le, _⟩ := odeSol_limit_props hB hp
  obtain ⟨_, _, hp_dpos, _⟩ := odeSol_barrier_enclosure hB hp
  obtain ⟨hF_pos, hFb_pos, _⟩ := eff_pos_deriv_pt hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨_, hFbc, _, hHbc⟩ := cont_eff_and_gf_int hG hf_pos hf_cd.continuous hf_int hf2_int
  have hap := (odeSol_apriori_estimates hK hγc hf_pos hF_pos hFb_pos hp).1
  have hK1 : 0 ≤ ((K : ℝ) - 1) * γc := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
    nlinarith
  have hd (t : ℝ) (ht : t < 0) :=
    etaPlus3_xi_hasDerivAt hG hf_pos hf_cd.continuous hf_int hf2_int hp n ht.ne
  have hmono : ∀ s ∈ Ioo ξ 0,
      etaPlus3 K γc γd f g n ξ (p ξ) ≤ etaPlus3 K γc γd f g n s (p s) := fun s hs ↦ by
    refine le_of_hasDerivAt_nonneg_Ioo hs.1.le
      (fun t ht ↦ (hd t (ht.2.trans_lt hs.2)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hd t (ht.2.trans hs.2)) fun t ht ↦ ?_
    have ht0 : t < 0 := ht.2.trans hs.2
    have hp_d : 0 < deriv p t := hp_dpos t ht0.ne
    have hA_ge : 0 ≤ odeNumA3 K γc γd g n t (p t) := by
      have h1 : odeNumA K γc γd g t (p t) ≤ odeNumA3 K γc γd g n t (p t) := by
        simpa only [odeNumA3_diag] using odeNumA3_monotone_fst hB t (p t) (ht0.trans hn).le
      exact (hap t ht0).2.1.trans h1
    have hB_neg : odeDenPlus3 K γc γd f g n t (p t) < 0 := by
      rw [odeDenPlus3_apply]
      have hdiv : 0 < effSurvival f (effY3 K γc n t (p t)) / f (effY3 K γc n t (p t)) :=
        div_pos (hFb_pos _) (hf_pos _)
      linarith
    exact mul_nonneg (hf_pos _).le (sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos hp_d.le hB_neg.le).trans (mul_nonneg hK1 hA_ge)))
  have hlim : Tendsto (fun t ↦ etaPlus3 K γc γd f g n t (p t)) (𝓝[<] 0)
      (𝓝 (etaPlus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p))) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hy : Tendsto (fun t ↦ effY3 K γc n t (p t)) (𝓝[<] 0)
        (𝓝 (effY3 K γc n 0 (limUnder (𝓝[<] 0) p))) := by
      simp only [effY3_apply]
      exact (h0M.add tendsto_const_nhds).add (tendsto_const_nhds.mul ht0)
    simp only [etaPlus3_apply]
    exact ((h0M.sub tendsto_const_nhds).mul (hFbc.continuousAt.tendsto.comp hy)).sub
      (hHbc.continuousAt.tendsto.comp hy)
  have hle_0M : etaPlus3 K γc γd f g n ξ (p ξ) ≤
      etaPlus3 K γc γd f g n 0 (limUnder (𝓝[<] 0) p) :=
    ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT hξ) fun s hs ↦ hmono s hs)
  exact hle_0M.trans (etaPlus3_zero_le_diag hB hG hf2_int hp hFOli hn h0le)

/-- Truncation bound for `η_+` when `deriv P₁ n ≤ ℓ_*` (`⊥ < ℓ_*`, `n > 0`). -/
private theorem etaPlus3_llim_le_diag {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hG : AssG g)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) {n : ℝ} (hn : 0 < n)
    (hl : ⊥ < sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0)) :
    ((sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0)).toReal - γd * n) * (∫ u, f u) -
        ∫ u, g u * f u ≤
      etaPlus3 K γc γd f g n n (p n) := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _, _, _, _, hf_cd, _, hf_pos, hf_int, _⟩
  obtain ⟨_, hgf_int⟩ := eff_abs_gf_integrable hG hf_pos hf_cd.continuous hf_int hf2_int
  obtain ⟨_, _, _, _, _, hp_lt, _⟩ := odeSol_limit_props hB hp
  let lStar := sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0)
  have hl_ne_top : lStar ≠ ⊤ :=
    ((sInf_le ⟨-1, by norm_num, rfl⟩ : lStar ≤ (p (-1) : EReal)).trans_lt
      (EReal.coe_lt_top _)).ne
  have hl_coe : ((lStar.toReal : ℝ) : EReal) = lStar := EReal.coe_toReal hl_ne_top hl.ne'
  have hsm := (isOligopolyODESol_iff.mp hp).1
  have hp_lim : Tendsto p atBot (𝓝 lStar.toReal) := by
    rw [← EReal.tendsto_coe, hl_coe]
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact (eventually_lt_atBot (0 : ℝ)).mono fun t ht ↦
        ha.trans_le (sInf_le ⟨t, ht, rfl⟩)
    · rw [gt_iff_lt, sInf_lt_iff] at hb; obtain ⟨_, ⟨t₀, ht₀, rfl⟩, bt₀⟩ := hb
      exact (eventually_le_atBot t₀).mono fun t ht ↦
        (EReal.coe_le_coe_iff.mpr (hsm.monotoneOn (ht.trans_lt ht₀).ne ht₀.ne ht)).trans_lt bt₀
  have hK1 : 0 < γc * ((K : ℝ) - 1) := by
    have : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
    nlinarith
  have hy_bot : Tendsto (fun t ↦ effY3 K γc n t (p t)) atBot atBot := by
    refine tendsto_atBot_mono' atBot ((eventually_lt_atBot (0 : ℝ)).mono fun t ht ↦ ?_)
      (tendsto_const_add_atBot (limUnder (𝓝[<] 0) p + γc * n)
        (tendsto_id.const_mul_atBot hK1))
    simp only [effY3_apply]
    dsimp only [Function.comp_apply, id_eq]
    linarith [hp_lt t ht]
  have hlim : Tendsto (fun t ↦ etaPlus3 K γc γd f g n t (p t)) atBot
      (𝓝 ((lStar.toReal - γd * n) * (∫ u, f u) - ∫ u, g u * f u)) := by
    simp only [etaPlus3_apply]
    have hFb_lim : Tendsto (fun t ↦ effSurvival f (effY3 K γc n t (p t))) atBot (𝓝 (∫ u, f u)) :=
      ((tendsto_setIntegral_Ioi_atBot hf_int).comp hy_bot).congr fun t ↦ (effSurvival_def f _).symm
    have hH_lim : Tendsto (fun t ↦ ∫ u in Set.Ioi (effY3 K γc n t (p t)), g u * f u) atBot
        (𝓝 (∫ u, g u * f u)) := (tendsto_setIntegral_Ioi_atBot hgf_int).comp hy_bot
    exact ((hp_lim.sub tendsto_const_nhds).mul hFb_lim).sub hH_lim
  exact le_of_tendsto hlim ((eventually_lt_atBot (0 : ℝ)).mono fun t ht ↦
    etaPlus3_le_diag_of_neg hB hG hf2_int hp hFOli hn ht)

end PointwiseOptimality

section ScheduleReconstruction

private lemma limUnder_congr' {α β : Type*} [Nonempty β] [TopologicalSpace β]
    {l : Filter α} {f g : α → β} (h : f =ᶠ[l] g) :
    limUnder l f = limUnder l g := by
  rw [limUnder, limUnder, Filter.map_congr h]

private lemma intervalIntegrable_of_strictMonoOn_compl_zero {p : ℝ → ℝ}
    (hsm : StrictMonoOn p ({0}ᶜ)) (hcd : ContDiffOn ℝ 1 p ({0}ᶜ)) (a b : ℝ) :
    IntervalIntegrable p volume a b := by
  have hpc : ContinuousOn p ({0}ᶜ) := hcd.continuousOn
  have h_le : ∀ u v : ℝ, u ≤ v → IntervalIntegrable p volume u v := fun u v huv ↦ by
    have hL : min (u - 1) (-1) < 0 := (min_le_right _ _).trans_lt (by norm_num)
    have hR : 0 < max (v + 1) 1 := one_pos.trans_le (le_max_right _ _)
    let C := max |p (min (u - 1) (-1))| |p (max (v + 1) 1)|
    have h_ae : (({0}ᶜ ∩ Ioc u v : Set ℝ) : Set ℝ) =ᵐ[volume] Ioc u v :=
      MeasureTheory.ae_iff.mpr <| measure_mono_null (fun x hx ↦ by
        by_contra h0
        exact hx (propext ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩))
        (measure_singleton (0 : ℝ))
    have h_aem : AEStronglyMeasurable p (volume.restrict (Ioc u v)) := by
      rw [← Measure.restrict_congr_set h_ae]
      exact (hpc.mono Set.inter_subset_left).aestronglyMeasurable
        (isOpen_compl_singleton.measurableSet.inter measurableSet_Ioc)
    have hIoc : IntegrableOn p (Ioc u v) volume := by
      refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' h_aem ?_
      rw [← Measure.restrict_congr_set h_ae]
      filter_upwards [ae_restrict_mem
        (isOpen_compl_singleton.measurableSet.inter measurableSet_Ioc)] with x ⟨hx0, hxu, hxv⟩
      have hx_mem : x ∈ ({0}ᶜ : Set ℝ) := hx0
      have h1 : p (min (u - 1) (-1)) ≤ p x :=
        (hsm hL.ne hx_mem ((min_le_left _ _).trans_lt (by linarith))).le
      have h2 : p x ≤ p (max (v + 1) 1) :=
        (hsm hx_mem hR.ne' ((lt_of_le_of_lt hxv (lt_add_one v)).trans_le (le_max_left _ _))).le
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_le_abs (p (min (u - 1) (-1))),
          le_max_left |p (min (u - 1) (-1))| |p (max (v + 1) 1)|],
        by linarith [le_abs_self (p (max (v + 1) 1)),
          le_max_right |p (min (u - 1) (-1))| |p (max (v + 1) 1)|]⟩
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr hIoc
  rcases le_total a b with hab | hba
  · exact h_le a b hab
  · exact (h_le b a hba).symm

/-- Reconstructs `P(n) = ∫_0^n p(x) dx` from an ODE solution `p`, proving differentiability
off `0`. -/
private theorem hasDerivAt_integral_odeSol {p : ℝ → ℝ} (hsm : StrictMonoOn p ({0}ᶜ))
    (hcd : ContDiffOn ℝ 1 p ({0}ᶜ)) {n : ℝ} (hn : n ≠ 0) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..t, p x) (p n) n :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_strictMonoOn_compl_zero hsm hcd 0 n)
    (hcd.continuousOn.stronglyMeasurableAtFilter isOpen_compl_singleton n hn)
    (hcd.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hn))

/-- `deriv (fun t ↦ ∫ x in 0..t, p x) n = p n` for `n ≠ 0`. -/
private theorem deriv_integral_odeSol {p : ℝ → ℝ} (hsm : StrictMonoOn p ({0}ᶜ))
    (hcd : ContDiffOn ℝ 1 p ({0}ᶜ)) {n : ℝ} (hn : n ≠ 0) :
    deriv (fun t ↦ ∫ x in (0 : ℝ)..t, p x) n = p n :=
  (hasDerivAt_integral_odeSol hsm hcd hn).deriv

/-- `P(n) = ∫_0^n p(x) dx` is a valid `C²`-off-`0` price schedule. -/
private theorem isPriceSchedule_integral_odeSol {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hp : IsOligopolyODESol K γc γd f g p) :
    IsPriceSchedule (fun n ↦ ∫ x in (0 : ℝ)..n, p x) := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  refine isPriceSchedule_iff.mpr ⟨intervalIntegral.continuous_primitive
    (intervalIntegrable_of_strictMonoOn_compl_zero hsm hcd) 0, intervalIntegral.integral_same, ?_⟩
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_compl_singleton).mpr
    ⟨fun n hn ↦ (hasDerivAt_integral_odeSol hsm hcd hn).differentiableAt.differentiableWithinAt,
      by simp, hcd.congr fun n hn ↦ deriv_integral_odeSol hsm hcd hn⟩

private lemma strictConvexOn_of_price_strictMono_deriv {P : ℝ → ℝ}
    (hPs : IsPriceSchedule P) (hm : StrictMonoOn (deriv P) ({0}ᶜ)) :
    StrictConvexOn ℝ Set.univ P := by
  have hN : StrictConvexOn ℝ (Iic 0) P :=
    (hm.mono fun _ (hx : _ ∈ interior (Iic 0)) ↦ by
      rw [interior_Iic] at hx; exact hx.ne).strictConvexOn_of_deriv
      (convex_Iic 0) hPs.continuous.continuousOn
  have hP : StrictConvexOn ℝ (Ici 0) P :=
    (hm.mono fun _ (hx : _ ∈ interior (Ici 0)) ↦ by
      rw [interior_Ici] at hx; exact hx.ne').strictConvexOn_of_deriv
      (convex_Ici 0) hPs.continuous.continuousOn
  have hslope {t s : ℝ} (ht : t < 0) (hs : 0 < s) :
      (P 0 - P t) / (0 - t) < (P s - P 0) / (s - 0) := by
    obtain ⟨c₁, hc₁, h₁⟩ := exists_deriv_eq_slope P ht hPs.continuous.continuousOn fun x hx ↦
      (hPs.differentiableAt hx.2.ne).differentiableWithinAt
    obtain ⟨c₂, hc₂, h₂⟩ := exists_deriv_eq_slope P hs hPs.continuous.continuousOn fun x hx ↦
      (hPs.differentiableAt hx.1.ne').differentiableWithinAt
    exact h₁ ▸ h₂ ▸ hm hc₁.2.ne hc₂.1.ne' (hc₁.2.trans hc₂.1)
  refine strictConvexOn_of_slope_strict_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
  by_cases hz0 : z ≤ 0
  · exact hN.slope_strict_mono_adjacent (mem_Iic.mpr (by linarith)) hz0 hxy hyz
  by_cases hx0 : 0 ≤ x
  · exact hP.slope_strict_mono_adjacent hx0 (mem_Ici.mpr (by linarith)) hxy hyz
  push Not at hz0 hx0; rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h2 := hslope hy hz0; rw [sub_zero, div_lt_div_iff₀ (by linarith) hz0] at h2
    exact (hN.slope_strict_mono_adjacent (mem_Iic.mpr hx0.le) (mem_Iic.mpr le_rfl) hxy hy).trans
      (by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  · exact hslope hx0 hz0
  · have h1 := hslope hx0 hy; rw [sub_zero, div_lt_div_iff₀ (by linarith) hy] at h1
    exact (show (P y - P x) / (y - x) < (P y - P 0) / (y - 0) by
      rw [sub_zero, div_lt_div_iff₀ (by linarith) hy]; nlinarith).trans
      (hP.slope_strict_mono_adjacent (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz0.le) hy hyz)

/-- `P(n) = ∫_0^n p(x) dx` is admissible for `K ≥ 2` dealers. -/
private theorem isAdmissible_integral_odeSol {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hp : IsOligopolyODESol K γc γd f g p) :
    IsAdmissible K γc (fun n ↦ ∫ x in (0 : ℝ)..n, p x) := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  have hPs := isPriceSchedule_integral_odeSol hp
  refine (isAdmissible_two_le_iff hK hγc).mpr
    ⟨hPs, strictConvexOn_of_price_strictMono_deriv hPs ?_⟩
  intro x hx y hy hxy
  rw [deriv_integral_odeSol hsm hcd hx, deriv_integral_odeSol hsm hcd hy]
  exact hsm hx hy hxy

/-- Two price schedules whose derivatives agree on `{0}ᶜ` are identical on `ℝ`. -/
private theorem eq_of_isPriceSchedule_eqOn_deriv {P₁ P₂ : ℝ → ℝ}
    (hP₁ : IsPriceSchedule P₁) (hP₂ : IsPriceSchedule P₂)
    (heq : Set.EqOn (deriv P₁) (deriv P₂) ({0}ᶜ)) : P₁ = P₂ := by
  funext n
  let D : ℝ → ℝ := fun x ↦ P₁ x - P₂ x
  have hDc : Continuous D := hP₁.continuous.sub hP₂.continuous
  have hD0 : D 0 = 0 := by simp [D, hP₁.map_zero, hP₂.map_zero]
  have hDd : ∀ x ≠ 0, HasDerivAt D 0 x := fun x hx ↦ by
    have h1 := (hP₁.differentiableAt hx).hasDerivAt.sub (hP₂.differentiableAt hx).hasDerivAt
    rwa [heq hx, sub_self] at h1
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope D hn hDc.continuousOn fun x hx ↦
      (hDd x hx.2.ne).differentiableAt.differentiableWithinAt
    have h0 := (hDd c hc.2.ne).deriv
    rw [h0, hD0, zero_sub] at hce
    have := (eq_div_iff (sub_ne_zero.mpr hn.ne.symm)).mp hce
    linarith
  · exact hP₁.map_zero.trans hP₂.map_zero.symm
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope D hn hDc.continuousOn fun x hx ↦
      (hDd x hx.1.ne').differentiableAt.differentiableWithinAt
    have h0 := (hDd c hc.1.ne').deriv
    rw [h0, hD0, sub_zero] at hce
    have := (eq_div_iff (sub_ne_zero.mpr hn.ne')).mp hce
    linarith

private lemma odeSol_integral_limits_and_marginalInv {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hp : IsOligopolyODESol K γc γd f g p) :
    let Pstar := fun n : ℝ ↦ ∫ x in (0 : ℝ)..n, p x
    limUnder (𝓝[<] 0) (deriv Pstar) = limUnder (𝓝[<] 0) p ∧
      limUnder (𝓝[>] 0) (deriv Pstar) = limUnder (𝓝[>] 0) p ∧
      leftSlopeLim Pstar = sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0) ∧
      rightSlopeLim Pstar = sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0) ∧
      (∀ n ≠ 0, (marginalInv Pstar ((p n : ℝ) : EReal)).toReal = n) := by
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
  have hAdm := isAdmissible_integral_odeSol hK hγc hp
  have hLimL : limUnder (𝓝[<] 0) (deriv Pstar) = limUnder (𝓝[<] 0) p :=
    limUnder_congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      deriv_integral_odeSol hsm hcd (mem_Iio.mp hx).ne)
  have hLimR : limUnder (𝓝[>] 0) (deriv Pstar) = limUnder (𝓝[>] 0) p :=
    limUnder_congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      deriv_integral_odeSol hsm hcd (mem_Ioi.mp hx).ne')
  have hL : leftSlopeLim Pstar = sInf ((fun t : ℝ ↦ (p t : EReal)) '' Set.Iio 0) := by
    rw [leftSlopeLim_def]; congr 1; ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by dsimp only [Pstar]; rw [deriv_integral_odeSol hsm hcd ht.ne]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by dsimp only [Pstar]; rw [deriv_integral_odeSol hsm hcd ht.ne]⟩
  have hR : rightSlopeLim Pstar = sSup ((fun t : ℝ ↦ (p t : EReal)) '' Set.Ioi 0) := by
    rw [rightSlopeLim_def]; congr 1; ext y; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by dsimp only [Pstar]; rw [deriv_integral_odeSol hsm hcd ht.ne']⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by dsimp only [Pstar]; rw [deriv_integral_odeSol hsm hcd ht.ne']⟩
  refine ⟨hLimL, hLimR, hL, hR, fun n hn ↦ ?_⟩
  rw [← deriv_integral_odeSol hsm hcd hn, marginalInv_deriv hK hγc hAdm hn, EReal.toReal_coe]

/-- Transfers `AssFOli` between `p` and `deriv (fun n ↦ ∫ x in 0..n, p x)`. -/
private theorem assFOli_integral_iff {γc γd : ℝ} {f g p : ℝ → ℝ}
    (hsm : StrictMonoOn p ({0}ᶜ)) (hcd : ContDiffOn ℝ 1 p ({0}ᶜ)) :
    AssFOli γc γd f g (deriv fun n ↦ ∫ x in (0 : ℝ)..n, p x) ↔ AssFOli γc γd f g p := by
  have hLimL : limUnder (𝓝[<] 0) (deriv fun n ↦ ∫ x in (0 : ℝ)..n, p x) =
      limUnder (𝓝[<] 0) p :=
    limUnder_congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      deriv_integral_odeSol hsm hcd (mem_Iio.mp hx).ne)
  have hLimR : limUnder (𝓝[>] 0) (deriv fun n ↦ ∫ x in (0 : ℝ)..n, p x) =
      limUnder (𝓝[>] 0) p :=
    limUnder_congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      deriv_integral_odeSol hsm hcd (mem_Ioi.mp hx).ne')
  rw [assFOli_def, assFOli_def, hLimL, hLimR]

end ScheduleReconstruction

section GlobalOptimality

private lemma barrier_eff_props {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      (∀ x, effCDF f x + effSurvival f x = ∫ y, f y) ∧
      (∀ y, HasDerivAt (effCDF f) (f y) y) ∧ (∀ y, HasDerivAt (effSurvival f) (-f y) y) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ y, f y := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hFd (y : ℝ) : HasDerivAt (effCDF f) (f y) y := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ x in (0 : ℝ)..t, f x := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 y)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hf_cont.continuousAt).const_add _
  have hFbd (y : ℝ) : HasDerivAt (effSurvival f) (-f y) y :=
    (show effSurvival f = fun t ↦ (∫ x, f x) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hFd y).const_sub _
  have hcd_mk {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
      ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    (funext fun x ↦ (hd x).deriv).symm ▸ hc⟩
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hsum, hFd, hFbd, hcd_mk hFd hf_cont, hcd_mk hFbd hf_cont.neg⟩

private lemma le_of_hasDerivAt_nonneg {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ φ' x) : φ a ≤ φ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hc hd
  have hdiff : φ b - φ a = φ' ξ * (b - a) := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
  linarith [mul_nonneg (hnn ξ hξ) (sub_nonneg.mpr hab)]

/-- Any `ODEBarrierHypotheses` tuple implies `AssG g`. -/
private theorem assG_of_barrier {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) : AssG g := by
  rcases odeBarrierHypotheses_iff.mp hB with ⟨_, _, _, hδ, hCg, _, _, hg_cd, _, _, _, hg_bnd, _⟩
  have hg_diff := hg_cd.differentiable one_ne_zero
  let C : ℝ := 1 + Cg + |g 0|
  have hC : 0 < C := by positivity
  refine assG_iff.mpr ⟨hg_cd, C, hC, fun y ↦ ?_⟩
  have hdb (c : ℝ) : |deriv g c| ≤ 1 + Cg := abs_le.mpr
    ⟨by linarith [(hg_bnd c).2], by linarith [(hg_bnd c).1]⟩
  have hslope {a b : ℝ} (hab : a < b) : |g b - g a| ≤ (1 + Cg) * (b - a) := by
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope g hab hg_cd.continuous.continuousOn
      hg_diff.differentiableOn
    rw [(div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hc.symm, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hdb c) (sub_pos.mpr hab).le
  have hlip : |g y - g 0| ≤ (1 + Cg) * |y| := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [← abs_neg (g y - g 0), neg_sub]
      simpa [abs_of_neg hy] using hslope hy
    · simp
    · simpa [abs_of_pos hy] using hslope hy
  have htri : |g y| ≤ |g y - g 0| + |g 0| := by
    simpa only [sub_add_cancel] using abs_add_le (g y - g 0) (g 0)
  dsimp only [C]; nlinarith [abs_nonneg y, abs_nonneg (g 0), mul_nonneg hCg.le (abs_nonneg y)]

/-- `ODEBarrierHypotheses` together with normalization `∫ f = 1` and second moment `y^2 f ∈ L¹`
implies `AssMon f g`. -/
private theorem assMon_of_barrier {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) (hf_one : ∫ y, f y = 1)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) : AssMon f g := by
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, hfP_bnd⟩
  obtain ⟨hF_pos, hFb_pos, _, hFd, hFbd, hF_cd, hFb_cd⟩ := barrier_eff_props hf_cd hf_pos hf_int
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
  let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
  have hz0_eq : z0 - g z0 = 0 := by
    have hA := hw_s.2.2.2.1 0; rw [hw_s.2.1, odeNumA_apply] at hA
    simp only [mul_zero, zero_sub, add_zero] at hA; linarith
  have hyM_lt : yMinus < z0 := by
    have h := (hv_s.2.2.1 0 le_rfl).2.1; rw [hv_s.1, mul_zero, add_zero] at h; exact h
  have hyM_eq : effCDF f yMinus / f yMinus + yMinus - g yMinus = 0 := by
    have hB0 := (hv_s.2.2.1 0 le_rfl).2.2
    rw [hv_s.1, odeDenMinus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0; linarith
  have hz0_lt : z0 < yPlus := by
    have h := (hvP_s.2.2.1 0 le_rfl).2.1; rw [hvP_s.1, mul_zero, add_zero] at h; exact h
  have hyP_eq : -(effSurvival f yPlus / f yPlus) + yPlus - g yPlus = 0 := by
    have hB0 := (hvP_s.2.2.1 0 le_rfl).2.2
    rw [hvP_s.1, odeDenPlus_def, odeNumA_apply] at hB0
    simp only [mul_zero, add_zero, zero_sub] at hB0; linarith
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  have hφM_cd : ContDiff ℝ 1 φM :=
    ((hF_cd.div hf_cd fun u ↦ (hf_pos u).ne').add contDiff_id).sub hg_cd
  have hφP_cd : ContDiff ℝ 1 φP :=
    (((hFb_cd.div hf_cd fun u ↦ (hf_pos u).ne').neg).add contDiff_id).sub hg_cd
  have hφM_d (y : ℝ) : HasDerivAt φM (1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y) y := by
    have hq := ((hFd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
    exact ((hq.fun_add (hasDerivAt_id y)).fun_sub (hgd y).hasDerivAt).congr_deriv (by ring)
  have hφP_d (y : ℝ) :
      HasDerivAt φP (1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y) y := by
    have hq := ((hFbd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
    have h1 := (hq.fun_neg.fun_add (hasDerivAt_id y)).fun_sub (hgd y).hasDerivAt
    exact h1.congr_deriv (by ring)
  have hφ0_d (y : ℝ) : HasDerivAt (fun u ↦ u - g u) (1 - deriv g y) y :=
    (hasDerivAt_id y).fun_sub (hgd y).hasDerivAt
  have hφM_ge : ∀ y ≥ yMinus, 0 ≤ φM y := fun y hy ↦ by
    rcases le_or_gt y z0 with hyz | hzy
    · have h := le_of_hasDerivAt_nonneg hy hφM_cd.continuous.continuousOn (fun u _ ↦ hφM_d u)
        fun u hu ↦ hδ.le.trans (hfM_bnd u (hu.2.le.trans hyz)).1
      change φM yMinus ≤ φM y at h; linarith
    · have h := le_of_hasDerivAt_nonneg hzy.le (continuous_id.sub hg_cd.continuous).continuousOn
        (fun u _ ↦ hφ0_d u) fun u _ ↦ hδ.le.trans (hg_bnd u).1
      have hdiv : 0 < effCDF f y / f y := div_pos (hF_pos y) (hf_pos y)
      change z0 - g z0 ≤ y - g y at h; dsimp only [φM]; linarith
  have hφP_le : ∀ y ≤ yPlus, φP y ≤ 0 := fun y hy ↦ by
    rcases le_or_gt z0 y with hzy | hyz
    · have h := le_of_hasDerivAt_nonneg hy hφP_cd.continuous.continuousOn (fun u _ ↦ hφP_d u)
        fun u hu ↦ hδ.le.trans (hfP_bnd u (hzy.trans hu.1.le)).1
      change φP y ≤ φP yPlus at h; linarith
    · have h := le_of_hasDerivAt_nonneg hyz.le (continuous_id.sub hg_cd.continuous).continuousOn
        (fun u _ ↦ hφ0_d u) fun u _ ↦ hδ.le.trans (hg_bnd u).1
      have hdiv : 0 < effSurvival f y / f y := div_pos (hFb_pos y) (hf_pos y)
      change y - g y ≤ z0 - g z0 at h; dsimp only [φP]; linarith
  have hbot : Tendsto φM atBot atBot := tendsto_atBot.mpr fun B ↦
    (eventually_le_atBot (min yMinus ((B + δ * yMinus) / δ))).mono fun y hy ↦ by
      have hd (u : ℝ) : HasDerivAt (fun t ↦ φM t - δ * t)
          (1 + deriv (fun s ↦ effCDF f s / f s) u - deriv g u - δ) u :=
        (hφM_d u).fun_sub (by simpa using (hasDerivAt_id' u).const_mul δ)
      have hle := le_of_hasDerivAt_nonneg (φ := fun t ↦ φM t - δ * t)
        (hy.trans (min_le_left _ _))
        (hφM_cd.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (fun u _ ↦ hd u) fun u hu ↦ sub_nonneg.mpr (hfM_bnd u (hu.2.le.trans hyM_lt.le)).1
      have hB := (le_div_iff₀ hδ).mp (hy.trans (min_le_right _ _))
      linarith
  have htop : Tendsto φP atTop atTop := tendsto_atTop.mpr fun B ↦
    (eventually_ge_atTop (max yPlus ((B + δ * yPlus) / δ))).mono fun y hy ↦ by
      have hd (u : ℝ) : HasDerivAt (fun t ↦ φP t - δ * t)
          (1 - deriv (fun s ↦ effSurvival f s / f s) u - deriv g u - δ) u :=
        (hφP_d u).fun_sub (by simpa using (hasDerivAt_id' u).const_mul δ)
      have hle := le_of_hasDerivAt_nonneg (φ := fun t ↦ φP t - δ * t)
        (le_trans (le_max_left _ _) hy)
        (hφP_cd.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (fun u _ ↦ hd u) fun u hu ↦ sub_nonneg.mpr (hfP_bnd u (hz0_lt.le.trans hu.1.le)).1
      have hB := (div_le_iff₀ hδ).mp (le_trans (le_max_right _ _) hy)
      linarith
  rw [assMon_def, assMonLiteral_def]
  exact ⟨⟨hf_pos, hf_cd.continuous, hf_int, hf_one, hf2_int,
    ⟨hφM_cd.contDiffOn, fun y hy ↦ (hφM_d y).deriv ▸
      hδ.trans_le (hfM_bnd y (hy.le.trans hyM_lt.le)).1, hφM_ge⟩,
    ⟨hφP_cd.contDiffOn, fun y hy ↦ (hφP_d y).deriv ▸
      hδ.trans_le (hfP_bnd y (hz0_lt.le.trans hy.le)).1, hφP_le⟩⟩,
    ⟨yMinus, hyM_eq⟩, ⟨yPlus, hyP_eq⟩, hbot, htop⟩

private lemma payoffEReal_pos_mul_le_of_le {c : ℝ} (hc : 0 < c) {φ₁ φ₂ : ℝ → ℝ}
    (hle : payoffEReal φ₁ ≤ payoffEReal φ₂) :
    payoffEReal (fun y ↦ c * φ₁ y) ≤ payoffEReal (fun y ↦ c * φ₂ y) := by
  classical
  have hmax (h : ℝ → ℝ) : (fun y ↦ max (c * h y) 0) = fun y ↦ c * max (h y) 0 := funext fun y ↦ by
    rcases le_total 0 (h y) with hy | hy
    · rw [max_eq_left hy, max_eq_left (mul_nonneg hc.le hy)]
    · rw [max_eq_right hy, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le hy), mul_zero]
  have hint_iff (h : ℝ → ℝ) : Integrable (fun y ↦ c * h y) volume ↔ Integrable h volume :=
    ⟨fun hi ↦ (hi.const_mul c⁻¹).congr (ae_of_all _ fun y ↦ by field_simp [hc.ne']),
      fun hi ↦ hi.const_mul c⟩
  have hpos_iff (h : ℝ → ℝ) :
      Integrable (fun y ↦ max (c * h y) 0) volume ↔ Integrable (fun y ↦ max (h y) 0) volume := by
    rw [hmax]; exact hint_iff (fun y ↦ max (h y) 0)
  by_cases hi1 : Integrable φ₁ volume <;> by_cases hi2 : Integrable φ₂ volume
  · rw [payoffEReal_of_integrable ((hint_iff φ₁).mpr hi1),
      payoffEReal_of_integrable ((hint_iff φ₂).mpr hi2), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, EReal.coe_le_coe_iff]
    rw [payoffEReal_of_integrable hi1, payoffEReal_of_integrable hi2, EReal.coe_le_coe_iff] at hle
    exact mul_le_mul_of_nonneg_left hle hc.le
  · by_cases hp2 : Integrable (fun y ↦ max (φ₂ y) 0) volume
    · rw [payoffEReal_of_integrable hi1, payoffEReal_of_not_integrable_of_posPart hi2 hp2] at hle
      exact absurd hle (not_le_of_gt (EReal.bot_lt_coe _))
    · have htop : payoffEReal (fun y ↦ c * φ₂ y) = ⊤ := by
        rw [payoffEReal_def]
        split_ifs with h1 h2
        · exact absurd ((hint_iff φ₂).mp h1) hi2
        · exact absurd ((hpos_iff φ₂).mp h2) hp2
        · rfl
      rw [htop]; exact le_top
  · by_cases hp1 : Integrable (fun y ↦ max (φ₁ y) 0) volume
    · rw [payoffEReal_of_not_integrable_of_posPart ((hint_iff φ₁).not.mpr hi1)
        ((hpos_iff φ₁).mpr hp1)]
      exact bot_le
    · have htop1 : payoffEReal φ₁ = ⊤ := by
        rw [payoffEReal_def]
        split_ifs
        rfl
      rw [htop1, payoffEReal_of_integrable hi2] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  · by_cases hp1 : Integrable (fun y ↦ max (φ₁ y) 0) volume
    · rw [payoffEReal_of_not_integrable_of_posPart ((hint_iff φ₁).not.mpr hi1)
        ((hpos_iff φ₁).mpr hp1)]
      exact bot_le
    · have htop1 : payoffEReal φ₁ = ⊤ := by
        rw [payoffEReal_def]
        split_ifs
        rfl
      rw [htop1] at hle
      have hp2 : ¬ Integrable (fun y ↦ max (φ₂ y) 0) volume := fun hp2 ↦ by
        rw [payoffEReal_of_not_integrable_of_posPart hi2 hp2] at hle
        exact absurd hle (not_le_of_gt bot_lt_top)
      have htop2 : payoffEReal (fun y ↦ c * φ₂ y) = ⊤ := by
        rw [payoffEReal_def]
        split_ifs with h1 h2
        · exact absurd ((hint_iff φ₂).mp h1) hi2
        · exact absurd ((hpos_iff φ₂).mp h2) hp2
        · rfl
      rw [htop2]; exact le_top

/-- Positive density scaling preserves `dealerPayoffOli` ordering. -/
private theorem dealerPayoffOli_smul_pos_le {K : ℕ} {γc γd : ℝ} {f g Pstar P1 P2 : ℝ → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hle : dealerPayoffOli K γc γd (fun y ↦ c * f y) g Pstar P1 ≤
      dealerPayoffOli K γc γd (fun y ↦ c * f y) g Pstar P2) :
    dealerPayoffOli K γc γd f g Pstar P1 ≤ dealerPayoffOli K γc γd f g Pstar P2 := by
  have hrew (Q : ℝ → ℝ) : (fun y ↦ if hK : 0 < K then
      let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then Q else Pstar) y ⟨0, hK⟩
      (Q n1 - g y * n1 - (γd / 2) * n1 ^ 2) * f y else 0) =
      fun y ↦ c⁻¹ * (if hK : 0 < K then
        let n1 := optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then Q else Pstar) y ⟨0, hK⟩
        (Q n1 - g y * n1 - (γd / 2) * n1 ^ 2) * (c * f y) else 0) := funext fun y ↦ by
    split_ifs with hK
    · field_simp [hc.ne']
    · ring
  rw [dealerPayoffOli_def, dealerPayoffOli_def, hrew P1, hrew P2]
  exact payoffEReal_pos_mul_le_of_le (inv_pos.mpr hc) (by simpa [dealerPayoffOli_def] using hle)

/-- Normalizing a positive integrable density `f` by `(∫ f)⁻¹` preserves `ODEBarrierHypotheses`,
`IsOligopolyODESol`, and `AssFOli`. -/
private theorem scale_barrier_props {K : ℕ} {γc γd : ℝ} {f g p : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) :
    let c := ∫ t, f t
    let f₁ := fun y ↦ c⁻¹ * f y
    0 < c ∧ (∫ y, f₁ y = 1) ∧ Integrable (fun y ↦ y ^ 2 * f₁ y) volume ∧
      (∀ u, effCDF f₁ u = c⁻¹ * effCDF f u) ∧ (∀ u, effSurvival f₁ u = c⁻¹ * effSurvival f u) ∧
      (∀ u, effCDF f₁ u / f₁ u = effCDF f u / f u) ∧
      (∀ u, effSurvival f₁ u / f₁ u = effSurvival f u / f u) ∧
      ODEBarrierHypotheses K γc γd f₁ g δ Cg Cf ∧
      (IsOligopolyODESol K γc γd f g p → IsOligopolyODESol K γc γd f₁ g p) ∧
      (AssFOli γc γd f g p → AssFOli γc γd f₁ g p) := by
  intro c f₁
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, hγd, hδ, hCg, hCf, hf_cd, hg_cd, hf_pos, hf_int, hCg_le, hg_bnd, hg_lt,
      hfM_bnd, hfP_bnd⟩
  obtain ⟨hFp, hFbp, hsum, _⟩ := barrier_eff_props hf_cd hf_pos hf_int
  have hc : 0 < c := by linarith [hFp 0, hFbp 0, hsum 0]
  have hf1_pos : ∀ y, 0 < f₁ y := fun y ↦ mul_pos (inv_pos.mpr hc) (hf_pos y)
  have hf1_int : Integrable f₁ volume := hf_int.const_mul c⁻¹
  have hf1_one : ∫ y, f₁ y = 1 := by
    rw [show (∫ y, f₁ y) = c⁻¹ * ∫ y, f y from MeasureTheory.integral_const_mul c⁻¹ f,
      inv_mul_cancel₀ hc.ne']
  have hf1_sq : Integrable (fun y ↦ y ^ 2 * f₁ y) volume :=
    (hf2_int.const_mul c⁻¹).congr (ae_of_all _ fun y ↦ by dsimp [f₁]; ring)
  have hF1 (u : ℝ) : effCDF f₁ u = c⁻¹ * effCDF f u := by
    rw [effCDF_def, effCDF_def, MeasureTheory.integral_const_mul]
  have hFb1 (u : ℝ) : effSurvival f₁ u = c⁻¹ * effSurvival f u := by
    rw [effSurvival_def, effSurvival_def, MeasureTheory.integral_const_mul]
  have hqF (u : ℝ) : effCDF f₁ u / f₁ u = effCDF f u / f u := by
    rw [hF1]; dsimp [f₁]; field_simp [hc.ne', (hf_pos u).ne']
  have hqFb (u : ℝ) : effSurvival f₁ u / f₁ u = effSurvival f u / f u := by
    rw [hFb1]; dsimp [f₁]; field_simp [hc.ne', (hf_pos u).ne']
  have hqF_eq : (fun u ↦ effCDF f₁ u / f₁ u) = fun u ↦ effCDF f u / f u := funext hqF
  have hqFb_eq : (fun u ↦ effSurvival f₁ u / f₁ u) = fun u ↦ effSurvival f u / f u := funext hqFb
  have hqFb_neg : (fun u ↦ -(effSurvival f₁ u / f₁ u)) = fun u ↦ -(effSurvival f u / f u) :=
    funext fun u ↦ by rw [hqFb u]
  refine ⟨hc, hf1_one, hf1_sq, hF1, hFb1, hqF, hqFb, ?_, fun hp ↦ ?_, fun hFOli ↦ ?_⟩
  · refine odeBarrierHypotheses_iff.mpr ⟨hK, hγc, hγd, hδ, hCg, hCf, contDiff_const.mul hf_cd,
      hg_cd, hf1_pos, hf1_int, hCg_le, hg_bnd, hg_lt, ?_, ?_⟩
    · simp only [hqF_eq]; exact hfM_bnd
    · simp only [hqFb_eq]; exact hfP_bnd
  · rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, hM, hP⟩
    refine isOligopolyODESol_iff.mpr ⟨hsm, hcd, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · simpa only [odeDenMinus_def, hqF] using hM n hn
    · simpa only [odeDenPlus_def, hqFb] using hP n hn
  · simpa only [assFOli_def, hqF_eq, hqFb_neg] using hFOli

private lemma deriv_P_bounds_of_adm {K : ℕ} {γc : ℝ} {P : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hP : IsAdmissible K γc P) :
    (∀ x b : ℝ, 0 < x → x ≤ b → limUnder (𝓝[>] 0) (deriv P) ≤ deriv P x ∧ deriv P x ≤ deriv P b) ∧
      (∀ a x : ℝ, a ≤ x → x < 0 →
        deriv P a ≤ deriv P x ∧ deriv P x ≤ limUnder (𝓝[<] 0) (deriv P)) := by
  have h1 := isAdmissible_one_of_isAdmissible hK hγc hP
  have hd := deriv_strictMonoOn_of_isAdmissible hK hγc hP
  have hdr := tendsto_deriv_right_zero_of_isAdmissible_one h1
  have hdl := tendsto_deriv_left_zero_of_isAdmissible_one h1
  refine ⟨fun x b hx hxb ↦ ⟨?_, hd.monotoneOn hx.ne' (hx.trans_le hxb).ne' hxb⟩,
    fun a x hax hx ↦ ⟨hd.monotoneOn (hax.trans_lt hx).ne hx.ne hax, ?_⟩⟩
  · exact le_of_tendsto hdr (eventually_of_mem (Ioo_mem_nhdsGT hx) fun t ht ↦
      (hd ht.1.ne' hx.ne' ht.2).le)
  · exact ge_of_tendsto hdl (eventually_of_mem (Ioo_mem_nhdsLT hx) fun t ht ↦
      (hd hx.ne ht.2.ne ht.1).le)

private lemma intervalIntegral_deriv_sub_linear_eq {K : ℕ} {γc γd : ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
    {P : ℝ → ℝ} (hP : IsAdmissible K γc P) {n : ℝ} (hn : n ≠ 0) :
    IntervalIntegrable (fun x ↦ deriv P x - γd * x) volume 0 n ∧
      ∫ x in (0 : ℝ)..n, (deriv P x - γd * x) = P n - (γd / 2) * n ^ 2 := by
  have hPs := hP.isPriceSchedule
  have hFc : Continuous (fun x ↦ P x - (γd / 2) * x ^ 2) :=
    hPs.continuous.sub (continuous_const.mul (continuous_pow 2))
  have hFd : ∀ x ≠ 0, HasDerivAt (fun t ↦ P t - (γd / 2) * t ^ 2) (deriv P x - γd * x) x :=
    fun x hx ↦ (hPs.differentiableAt hx).hasDerivAt.fun_sub
      (((hasDerivAt_pow 2 x).const_mul (γd / 2)).congr_deriv (by ring))
  have hwm : Measurable (fun x ↦ deriv P x - γd * x) :=
    (measurable_deriv P).sub (measurable_const.mul measurable_id)
  have hbnds := deriv_P_bounds_of_adm hK hγc hP
  rcases lt_or_gt_of_ne hn with h | h
  · have hIoc : IntegrableOn (fun x ↦ deriv P x - γd * x) (Ioc n 0) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := |deriv P n| +
        |limUnder (𝓝[<] 0) (deriv P)| + |γd| * |n|)).mono' hwm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨h1, h2⟩ := hbnds.2 n x hx.1.le hx.2
      have ha1 : |deriv P x| ≤ |deriv P n| + |limUnder (𝓝[<] 0) (deriv P)| := abs_le.mpr
        ⟨by linarith [neg_le_abs (deriv P n), abs_nonneg (limUnder (𝓝[<] 0) (deriv P))],
         by linarith [le_abs_self (limUnder (𝓝[<] 0) (deriv P)), abs_nonneg (deriv P n)]⟩
      have ha2 : |γd * x| ≤ |γd| * |n| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by
          rw [abs_of_neg hx.2, abs_of_neg h]; linarith [hx.1]) (abs_nonneg _)
      exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (add_le_add ha1 ha2))
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hIoc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn
      (fun _ hx ↦ hFd _ hx.2.ne) hint
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero, zero_sub] at hftc
    exact ⟨hint.symm, by rw [intervalIntegral.integral_symm, hftc]; ring⟩
  · have hIoc : IntegrableOn (fun x ↦ deriv P x - γd * x) (Ioc 0 n) := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := |limUnder (𝓝[>] 0) (deriv P)| +
        |deriv P n| + |γd| * |n|)).mono' hwm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      obtain ⟨h1, h2⟩ := hbnds.1 x n hx.1 hx.2
      have ha1 : |deriv P x| ≤ |limUnder (𝓝[>] 0) (deriv P)| + |deriv P n| := abs_le.mpr
        ⟨by linarith [neg_le_abs (limUnder (𝓝[>] 0) (deriv P)), abs_nonneg (deriv P n)],
         by linarith [le_abs_self (deriv P n), abs_nonneg (limUnder (𝓝[>] 0) (deriv P))]⟩
      have ha2 : |γd * x| ≤ |γd| * |n| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by
          rw [abs_of_pos hx.1, abs_of_pos h]; exact hx.2) (abs_nonneg _)
      exact (Real.norm_eq_abs _).trans_le ((abs_sub _ _).trans (add_le_add ha1 ha2))
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mpr hIoc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.le hFc.continuousOn
      (fun _ hx ↦ hFd _ hx.1.ne') hint
    simp only [hPs.map_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hftc; exact ⟨hint, hftc⟩

private lemma integrable_fubini_oli_half_eq {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar))
    (s c₀ : ℝ) (hs : |s| = 1) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hlen : ∀ y, a y < b y → b y - a y =
      |optTradeHet K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩|)
    (hbnd : ∀ y, a y < b y → ∀ x ∈ Ioo (a y) (b y),
      |deriv P1 x - γd * x| ≤
        c₀ + (1 + γc * (K : ℝ) * (exists_linear_bound_optTradeHet hK hγc hcomp).choose +
          |γd| * (exists_linear_bound_optTradeHet hK hγc hcomp).choose) * (1 + |y|)) :
    Integrable (fun p : ℝ × ℝ ↦ if a p.1 < p.2 ∧ p.2 < b p.1
      then s * ((deriv P1 p.2 - γd * p.2) - g p.1) * f p.1 else 0) (volume.prod volume) := by
  rcases assG_iff.mp hG with ⟨hg_cd, Cg, _, hCg⟩
  let Cn := (exists_linear_bound_optTradeHet hK hγc hcomp).choose
  have hCn_spec := (exists_linear_bound_optTradeHet hK hγc hcomp).choose_spec
  have hCn_pos : 0 < Cn := hCn_spec.1
  let A1 : ℝ := |c₀| + 1 + γc * (K : ℝ) * Cn + |γd| * Cn + Cg
  have hA1 : 0 ≤ A1 := by positivity
  let F : ℝ × ℝ → ℝ := fun p ↦ if a p.1 < p.2 ∧ p.2 < b p.1
    then s * ((deriv P1 p.2 - γd * p.2) - g p.1) * f p.1 else 0
  have hF_meas : Measurable F := Measurable.ite
    ((measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst)))
    ((measurable_const.mul ((((measurable_deriv P1).sub (measurable_const.mul measurable_id)).comp
      measurable_snd).sub (hg_cd.continuous.measurable.comp measurable_fst))).mul
      (hf_cont.measurable.comp measurable_fst)) measurable_const
  have hmaj : Integrable (fun y ↦ Cn * A1 * (1 + |y|) ^ 2 * f y) volume := by
    refine ((hf_int.add hf2_int).const_mul (2 * (Cn * A1))).mono'
      (((continuous_const.mul ((continuous_const.add continuous_abs).pow 2)).mul
        hf_cont)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCn_pos.le hA1)
      (sq_nonneg _)) (hf_pos y).le)]
    have hsq1 : (1 + |y|) ^ 2 ≤ 2 * (1 + y ^ 2) := by
      nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hCn_pos.le hA1))
      (hf_pos y).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF_meas.enorm.aemeasurable]
  refine (lintegral_mono fun y ↦ ?_).trans_lt hmaj.hasFiniteIntegral
  let Cy := A1 * (1 + |y|) * f y
  have hCy : 0 ≤ Cy := mul_nonneg (mul_nonneg hA1 (by positivity)) (hf_pos y).le
  by_cases hab : a y < b y
  · have hlen_le : b y - a y ≤ Cn * (1 + |y|) := (hlen y hab).trans_le (hCn_spec.2 y ⟨0, by omega⟩)
    calc ∫⁻ x, ‖F (y, x)‖ₑ
        ≤ ∫⁻ x, (Ioo (a y) (b y)).indicator (fun _ ↦ ENNReal.ofReal Cy) x :=
          lintegral_mono fun x ↦ by
            by_cases hx : a y < x ∧ x < b y
            · rw [Set.indicator_of_mem (mem_Ioo.mpr hx)]
              simp only [F, hx.1, hx.2, and_self, ↓reduceIte, Real.enorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (hf_pos y).le]
              refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (hf_pos y).le
              have h1 := hbnd y hab x hx
              have h2 := hCg y
              have h3 : c₀ ≤ |c₀| * (1 + |y|) := (le_abs_self c₀).trans (le_mul_of_one_le_right
                (abs_nonneg _) (by linarith [abs_nonneg y]))
              have h4 : c₀ + (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|) +
                  Cg * (1 + |y|) ≤ A1 * (1 + |y|) := by dsimp [A1]; linarith
              linarith
            · rw [Set.indicator_of_notMem (mem_Ioo.not.mpr hx)]; simp [F, hx]
      _ ≤ ‖Cn * A1 * (1 + |y|) ^ 2 * f y‖ₑ := by
          rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
            ← ENNReal.ofReal_mul hCy, Real.enorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (by positivity) (hf_pos y).le)]
          exact ENNReal.ofReal_le_ofReal (by
            calc Cy * (b y - a y) ≤ Cy * (Cn * (1 + |y|)) :=
                  mul_le_mul_of_nonneg_left hlen_le hCy
              _ = Cn * A1 * (1 + |y|) ^ 2 * f y := by dsimp [Cy]; ring)
  · rw [show (fun x ↦ ‖F (y, x)‖ₑ) = fun _ ↦ 0 from funext fun x ↦ by
      simp only [F, show ¬(a y < x ∧ x < b y) from fun h ↦ hab (h.1.trans h.2), ↓reduceIte,
        enorm_zero], lintegral_zero]; exact bot_le

private lemma priceSchedule_sub_le_of_deriv_le {P : ℝ → ℝ} (hPs : IsPriceSchedule P)
    {M : ℝ} (hM : ∀ c ≠ 0, deriv P c ≤ M) {a b : ℝ} (hab : a ≤ b) :
    P b - P a ≤ M * (b - a) := by
  have hmvt {u v : ℝ} (huv : u < v) (h0 : 0 ∉ Ioo u v) : P v - P u ≤ M * (v - u) := by
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P huv hPs.continuous.continuousOn fun x hx ↦
      (hPs.differentiableAt (fun h0x ↦ h0 (h0x ▸ hx))).differentiableWithinAt
    rw [(div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hce.symm]
    exact mul_le_mul_of_nonneg_right (hM c fun h0c ↦ h0 (h0c ▸ hc)) (sub_nonneg.mpr huv.le)
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  by_cases h0 : (0 : ℝ) ∈ Ioo a b
  · linarith [hmvt h0.1 (fun h ↦ h.2.ne rfl), hmvt h0.2 (fun h ↦ h.1.ne' rfl)]
  · exact hmvt hlt h0

private lemma priceSchedule_le_sub_of_le_deriv {P : ℝ → ℝ} (hPs : IsPriceSchedule P)
    {M : ℝ} (hM : ∀ c ≠ 0, M ≤ deriv P c) {a b : ℝ} (hab : a ≤ b) :
    M * (b - a) ≤ P b - P a := by
  have hmvt {u v : ℝ} (huv : u < v) (h0 : 0 ∉ Ioo u v) : M * (v - u) ≤ P v - P u := by
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope P huv hPs.continuous.continuousOn fun x hx ↦
      (hPs.differentiableAt (fun h0x ↦ h0 (h0x ▸ hx))).differentiableWithinAt
    rw [(div_eq_iff (sub_ne_zero.mpr huv.ne')).mp hce.symm]
    exact mul_le_mul_of_nonneg_right (hM c fun h0c ↦ h0 (h0c ▸ hc)) (sub_nonneg.mpr huv.le)
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  by_cases h0 : (0 : ℝ) ∈ Ioo a b
  · linarith [hmvt h0.1 (fun h ↦ h.2.ne rfl), hmvt h0.2 (fun h ↦ h.1.ne' rfl)]
  · exact hmvt hlt h0

private lemma sum_update_gen {K : ℕ} (F : Fin K → ℝ → ℝ) (n : Fin K → ℝ) (k : Fin K) (a : ℝ) :
    ∑ j : Fin K, F j (Function.update n k a j) = ∑ j : Fin K, F j (n j) - F k (n k) + F k a := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun j ↦ F j (n j)) (Finset.mem_univ k), Function.update_self,
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  ring

private lemma fubini_split_of_compat {K : ℕ} {γc γd : ℝ} {f g Pstar P1 : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hMon : AssMon f g)
    (hAdm_1 : IsAdmissible K γc P1)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦ if k.1 = 0 then P1 else Pstar)) :
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y ⟨0, by omega⟩
    let w : ℝ → ℝ := fun x ↦ deriv P1 x - γd * x
    let Ineg : ℝ → ℝ := fun x ↦ ∫ y, if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0
    let Ipos : ℝ → ℝ := fun x ↦ ∫ y, if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0
    IntegrableOn Ineg (Set.Iio 0) volume ∧ IntegrableOn Ipos (Set.Ioi 0) volume ∧
      dealerPayoffOli K γc γd f g Pstar P1 =
        (((∫ x in Set.Iio 0, Ineg x) + (∫ x in Set.Ioi 0, Ipos x) : ℝ) : EReal) := by
  let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
  let k0 : Fin K := ⟨0, by omega⟩
  let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y k0
  let w : ℝ → ℝ := fun x ↦ deriv P1 x - γd * x
  have hMon0 := hMon
  rw [assMon_def, assMonLiteral_def] at hMon0
  rcases hMon0 with ⟨⟨hf_pos, hf_cont, hf_int, _, hf2_int, _⟩, _⟩
  have hn_meas : Measurable nOfY := (continuous_optTradeHet hK hγc hcomp k0).measurable
  have hCn_spec := (exists_linear_bound_optTradeHet hK hγc hcomp).choose_spec
  let Cn := (exists_linear_bound_optTradeHet hK hγc hcomp).choose
  have hbnds := deriv_P_bounds_of_adm hK hγc hAdm_1
  have hd_bnd (y : ℝ) (hy : nOfY y ≠ 0) :
      |deriv P1 (nOfY y)| ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := by
    have h0 := optTradeHet_foc hK hγc hcomp (y := y) (k := k0) hy
    have hfoc : deriv P1 (nOfY y) = y - γc * ∑ j : Fin K, optTradeHet K γc P y j := by
      simp only [k0, ↓reduceIte] at h0; linarith
    rw [hfoc]
    have hs : |∑ j : Fin K, optTradeHet K γc P y j| ≤ (K : ℝ) * (Cn * (1 + |y|)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
        show |optTradeHet K γc P y j| ≤ Cn * (1 + |y|) from hCn_spec.2 y j).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    calc |y - γc * ∑ j, optTradeHet K γc P y j|
        ≤ |y| + γc * |∑ j, optTradeHet K γc P y j| := by
          simpa [abs_mul, abs_of_pos hγc] using abs_sub y (γc * ∑ j, optTradeHet K γc P y j)
      _ ≤ |y| + γc * ((K : ℝ) * (Cn * (1 + |y|))) := by
          linarith [mul_le_mul_of_nonneg_left hs hγc.le]
      _ ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := by nlinarith [abs_nonneg y]
  have hF_pos : Integrable (fun p : ℝ × ℝ ↦ if 0 < p.2 ∧ p.2 < nOfY p.1
      then (w p.2 - g p.1) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_oli_half_eq (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int
      hcomp 1 |limUnder (𝓝[>] 0) (deriv P1)| abs_one measurable_const hn_meas
      (fun y hy ↦ by rw [sub_zero, abs_of_pos hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨y, x⟩ ↦ by dsimp only [w]; simp only [one_mul])
    change |deriv P1 x - γd * x| ≤ |limUnder (𝓝[>] 0) (deriv P1)| +
      (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|)
    obtain ⟨h1, h2⟩ := hbnds.1 x (nOfY y) hx.1 hx.2.le
    have hd := hd_bnd y hy.ne'
    have hM_nn : 0 ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) :=
      mul_nonneg (by have := hCn_spec.1; positivity) (by positivity)
    have hdx_bnd : |deriv P1 x| ≤ |limUnder (𝓝[>] 0) (deriv P1)| +
        (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := abs_le.mpr
      ⟨by linarith [neg_le_abs (limUnder (𝓝[>] 0) (deriv P1)), (abs_le.mp hd).1, hM_nn],
       by linarith [(abs_le.mp hd).2, abs_nonneg (limUnder (𝓝[>] 0) (deriv P1)), hM_nn]⟩
    have hxg : |γd * x| ≤ |γd| * Cn * (1 + |y|) := by
      rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_pos hx.1]
      exact hx.2.le.trans ((le_abs_self _).trans
        (show |nOfY y| ≤ Cn * (1 + |y|) from hCn_spec.2 y k0))
    exact (abs_sub _ _).trans (by linarith)
  have hF_neg : Integrable (fun p : ℝ × ℝ ↦ if nOfY p.1 < p.2 ∧ p.2 < 0
      then (g p.1 - w p.2) * f p.1 else 0) (volume.prod volume) := by
    refine (integrable_fubini_oli_half_eq (γd := γd) hK hγc hG hf_pos hf_cont hf_int hf2_int
      hcomp (-1) |limUnder (𝓝[<] 0) (deriv P1)| (by simp) hn_meas measurable_const
      (fun y hy ↦ by rw [zero_sub, abs_of_neg hy]) fun y hy x hx ↦ ?_).congr
      (ae_of_all _ fun ⟨y, x⟩ ↦ by dsimp only [w]; split_ifs <;> ring)
    change |deriv P1 x - γd * x| ≤ |limUnder (𝓝[<] 0) (deriv P1)| +
      (1 + γc * (K : ℝ) * Cn + |γd| * Cn) * (1 + |y|)
    obtain ⟨h1, h2⟩ := hbnds.2 (nOfY y) x hx.1.le hx.2
    have hd := hd_bnd y hy.ne
    have hM_nn : 0 ≤ (1 + γc * (K : ℝ) * Cn) * (1 + |y|) :=
      mul_nonneg (by have := hCn_spec.1; positivity) (by positivity)
    have hdx_bnd : |deriv P1 x| ≤ |limUnder (𝓝[<] 0) (deriv P1)| +
        (1 + γc * (K : ℝ) * Cn) * (1 + |y|) := abs_le.mpr
      ⟨by linarith [(abs_le.mp hd).1, abs_nonneg (limUnder (𝓝[<] 0) (deriv P1)), hM_nn],
       by linarith [le_abs_self (limUnder (𝓝[<] 0) (deriv P1)), (abs_le.mp hd).2, hM_nn]⟩
    have hxg : |γd * x| ≤ |γd| * Cn * (1 + |y|) := by
      rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_neg hx.2]
      have : -nOfY y ≤ Cn * (1 + |y|) := (neg_le_abs _).trans (hCn_spec.2 y k0)
      linarith [hx.1]
    exact (abs_sub _ _).trans (by linarith)
  have hpay := dealerPayoffOli_eq_integral_of_areCompatible (γd := γd) hK hγc hG hMon hcomp
  have hφ_int := integrable_dealerPayoffOli_of_areCompatible (γd := γd) hK hγc hG hMon hcomp
  let φ : ℝ → ℝ := fun y ↦ (P1 (nOfY y) - g y * nOfY y - (γd / 2) * nOfY y ^ 2) * f y
  have hm1 : MeasurableSet {y : ℝ | nOfY y < 0} := measurableSet_lt hn_meas measurable_const
  have hm2 : MeasurableSet {y : ℝ | 0 < nOfY y} := measurableSet_lt measurable_const hn_meas
  have hm0 : MeasurableSet {y : ℝ | nOfY y ≠ 0} :=
    (measurableSet_eq_fun hn_meas (measurable_const (a := (0 : ℝ)))).compl
  have hzero : ∫ y in {y : ℝ | nOfY y ≠ 0}ᶜ, φ y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      have h0 : nOfY y = 0 := by simpa using hy
      simp [φ, h0, hAdm_1.isPriceSchedule.map_zero]
  have hsplit : ∫ y, φ y =
      (∫ y in {y : ℝ | nOfY y < 0}, φ y) + (∫ y in {y : ℝ | 0 < nOfY y}, φ y) := by
    have hdisj : Disjoint {y : ℝ | nOfY y < 0} {y : ℝ | 0 < nOfY y} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (show nOfY _ < 0 from h1).not_gt h2
    rw [← integral_add_compl hm0 hφ_int, hzero, add_zero,
      show {y : ℝ | nOfY y ≠ 0} = {y : ℝ | nOfY y < 0} ∪ {y : ℝ | 0 < nOfY y} from
        Set.ext fun _ ↦ ne_iff_lt_or_gt,
      setIntegral_union hdisj hm2 hφ_int.integrableOn hφ_int.integrableOn]
  have hswap_neg := integral_integral_swap (f := fun y x ↦
    if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) hF_neg
  have hswap_pos := integral_integral_swap (f := fun y x ↦
    if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) hF_pos
  have hLHS_neg : (∫ y, ∫ x, if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
      ∫ y in {y : ℝ | nOfY y < 0}, φ y := by
    rw [← MeasureTheory.integral_indicator hm1]
    congr 1; ext y; by_cases hy : nOfY y < 0
    · rw [Set.indicator_of_mem (show y ∈ {y | nOfY y < 0} from hy)]
      have hiw := intervalIntegral_deriv_sub_linear_eq (γd := γd) hK hγc hAdm_1 hy.ne
      have hset : (fun x ↦ if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
          (Ioo (nOfY y) 0).indicator (fun x ↦ (g y - w x) * f y) := funext fun x ↦ by
        by_cases hx : nOfY y < x ∧ x < 0 <;> simp [Set.indicator, hx]
      have hint_w : IntegrableOn w (Ioc (nOfY y) 0) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp hiw.1.symm
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_mul_const, integral_sub (integrableOn_const (C := g y) (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hint_w, setIntegral_const,
        Real.volume_real_Ioc_of_le hy.le, zero_sub, smul_eq_mul,
        ← intervalIntegral.integral_of_le hy.le]
      dsimp only [w, φ]
      rw [intervalIntegral.integral_symm, hiw.2]; ring
    · rw [Set.indicator_of_notMem (show y ∉ {y | nOfY y < 0} from hy)]
      simp [show ∀ x, ¬(nOfY y < x ∧ x < 0) from fun x h ↦ hy (h.1.trans h.2)]
  have hLHS_pos : (∫ y, ∫ x, if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
      ∫ y in {y : ℝ | 0 < nOfY y}, φ y := by
    rw [← MeasureTheory.integral_indicator hm2]
    congr 1; ext y; by_cases hy : 0 < nOfY y
    · rw [Set.indicator_of_mem (show y ∈ {y | 0 < nOfY y} from hy)]
      have hiw := intervalIntegral_deriv_sub_linear_eq (γd := γd) hK hγc hAdm_1 hy.ne'
      have hset : (fun x ↦ if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
          (Ioo 0 (nOfY y)).indicator (fun x ↦ (w x - g y) * f y) := funext fun x ↦ by
        by_cases hx : 0 < x ∧ x < nOfY y <;> simp [Set.indicator, hx]
      have hint_w : IntegrableOn w (Ioc 0 (nOfY y)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp hiw.1
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_mul_const, integral_sub hint_w (integrableOn_const (C := g y) (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)), setIntegral_const,
        Real.volume_real_Ioc_of_le hy.le, sub_zero, smul_eq_mul,
        ← intervalIntegral.integral_of_le hy.le, hiw.2]
      dsimp only [φ]; ring
    · rw [Set.indicator_of_notMem (show y ∉ {y | 0 < nOfY y} from hy)]
      simp [show ∀ x, ¬(0 < x ∧ x < nOfY y) from fun x h ↦ hy (h.1.trans h.2)]
  have hRHS_neg : (∫ x, ∫ y, if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0) =
      ∫ x in Set.Iio 0, ∫ y, if nOfY y < x ∧ x < 0 then (g y - w x) * f y else 0 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x < 0
    · rw [Set.indicator_of_mem (mem_Iio.mpr hx)]
    · rw [Set.indicator_of_notMem (mem_Iio.not.mpr hx)]
      simp [show ∀ y, ¬(nOfY y < x ∧ x < 0) from fun y h ↦ hx h.2]
  have hRHS_pos : (∫ x, ∫ y, if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0) =
      ∫ x in Set.Ioi 0, ∫ y, if 0 < x ∧ x < nOfY y then (w x - g y) * f y else 0 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hx)]
    · rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hx)]
      simp [show ∀ y, ¬(0 < x ∧ x < nOfY y) from fun y h ↦ hx h.1]
  refine ⟨hF_neg.integral_prod_right.integrableOn, hF_pos.integral_prod_right.integrableOn, ?_⟩
  rw [hpay]; congr 1
  rw [show (∫ y, _) = ∫ y, φ y from rfl, hsplit, ← hLHS_neg, ← hLHS_pos, hswap_neg, hswap_pos,
    hRHS_neg, hRHS_pos]

private lemma neg_integrand_le_etaMinus3_diag {K : ℕ} {γc γd : ℝ} {f g p P1 : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) (hAdm_1 : IsAdmissible K γc P1)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦
      if k.1 = 0 then P1 else fun n ↦ ∫ x in (0 : ℝ)..n, p x)) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y ⟨0, by
      have := (odeBarrierHypotheses_iff.mp hB).1; omega⟩
    ∀ x ∈ Set.Iio 0, (∫ y, if nOfY y < x ∧ x < 0 then
        (g y - (deriv P1 x - γd * x)) * f y else 0) ≤ etaMinus3 K γc γd f g x x (p x) := by
  intro Pstar P nOfY x hx
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  have hG : AssG g := assG_of_barrier hB
  rcases assG_iff.mp hG with ⟨_, Cg, _, hCg⟩
  have hf1_int : Integrable (fun y ↦ |y| * f y) volume := (hf_int.add hf2_int).mono'
    (continuous_abs.mul hf_cd.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, (hf_pos y).le])
  have hgf_int : Integrable (fun y ↦ g y * f y) volume := ((hf_int.add hf1_int).const_mul Cg).mono'
    (hg_cd.continuous.mul hf_cd.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      exact (mul_le_mul_of_nonneg_right (hCg y) (hf_pos y).le).trans_eq (by ring))
  let k0 : Fin K := ⟨0, by omega⟩; let j0 : Fin K := ⟨1, by omega⟩
  have hj0_ne : j0 ≠ k0 := fun h ↦ by have := congrArg Fin.val h; simp [j0, k0] at this
  have hP0 : P k0 = P1 := by simp [P, k0]
  have hPj : P j0 = Pstar := by simp [P, j0]
  have hAdm_star := isAdmissible_integral_odeSol hK hγc hp
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  obtain ⟨hLimL, hLimR, hLstar, hRstar, hInv⟩ := odeSol_integral_limits_and_marginalInv hK hγc hp
  have hx_mem : x < 0 := mem_Iio.mp hx
  let m : ℝ := deriv P1 x
  rcases le_or_gt (m : EReal) (compatLeftLim P) with hmL | hmL
  · have h_not : ∀ y, ¬(nOfY y < x) := fun y hny ↦ by
      have hne : nOfY y ≠ 0 := (hny.trans hx_mem).ne
      have him : nOfY y ∈ (fun z ↦ optTradeHet K γc P z k0) ''
          {z | optTradeHet K γc P z k0 ≠ 0} := ⟨y, hne, rfl⟩
      rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
      have hlt_d := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm_1 hne hx_mem.ne hny
      simp only [k0, ↓reduceIte] at him
      exact absurd (him.2.1.trans (EReal.coe_lt_coe_iff.mpr hlt_d)) (not_lt_of_ge hmL)
    rw [show (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
        fun _ ↦ 0 from funext fun y ↦ by simp [h_not y], MeasureTheory.integral_zero]
    exact etaMinus3_diag_nonneg hB hG hf2_int hp hx_mem
  · rcases lt_or_ge (m : EReal) (compatRightLim P) with hmR | hmR
    · let y0 : ℝ := oliEffY K γc Pstar x m
      have hcan : nOfY y0 = x := by
        have him : x ∈ {n : ℝ | n ≠ 0 ∧ compatLeftLim P < ((deriv (P k0) n : ℝ) : EReal) ∧
            ((deriv (P k0) n : ℝ) : EReal) < compatRightLim P} := by
          rw [hP0]; exact ⟨hx_mem.ne, hmL, hmR⟩
        rw [← image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
        rcases him with ⟨y, hy_ne, hy_eq⟩
        have hfoc := optTradeHet_foc_erase hK hγc hcomp (y := y) (k := k0) hy_ne
        have hsum : ∑ j ∈ Finset.univ.erase k0,
            (marginalInv (P j) ((m : ℝ) : EReal)).toReal =
            ((K : ℝ) - 1) * (marginalInv Pstar ((m : ℝ) : EReal)).toReal := by
          have hcon : ∀ j ∈ Finset.univ.erase k0, P j = Pstar := fun j hj ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
            simp [P, hj0]
          rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcon j hj]]
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
            Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        dsimp only at hy_eq
        simp only [k0, ↓reduceIte] at hfoc
        rw [hy_eq, hsum] at hfoc
        have hy_val : y = y0 := by
          dsimp only [y0, m]; rw [oliEffY_apply, hfoc]; ring
        exact hy_val ▸ hy_eq
      have h_eq (y : ℝ) : nOfY y < x ↔ y < y0 := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_contra! hle
          linarith [hcan.symm.trans_le (monotone_optTradeHet hK hγc hcomp k0 hle)]
        · have hy_neg : nOfY y < 0 := ((monotone_optTradeHet hK hγc hcomp k0 h.le).trans_eq
            hcan).trans_lt hx_mem
          have hlt := strictMonoOn_optTradeHet_tradeSet hK hγc hcomp k0
            hy_neg.ne (by change nOfY y0 ≠ 0; rw [hcan]; exact hx_mem.ne) h
          change nOfY y < nOfY y0 at hlt; rwa [hcan] at hlt
      have hint_eq : (∫ y, if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
          etaMinus3 K γc γd f g x ((marginalInv Pstar (m : EReal)).toReal) m := by
        rw [show (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
            (Iio y0).indicator (fun y ↦ g y * f y - (m - γd * x) * f y) from funext fun y ↦ by
          by_cases hy : y < y0
          · simp only [Set.indicator_of_mem (mem_Iio.mpr hy), hx_mem, (h_eq y).mpr hy,
              and_self, ↓reduceIte]; ring
          · simp only [Set.indicator_of_notMem (mem_Iio.not.mpr hy),
              show ¬(nOfY y < x ∧ x < 0) from fun h ↦ hy ((h_eq y).mp h.1), ↓reduceIte]]
        have hy0_eq : y0 = effY3 K γc x (marginalInv Pstar (m : EReal)).toReal m := by
          dsimp only [y0]; rw [oliEffY_apply, effY3_apply]
        rw [MeasureTheory.integral_indicator measurableSet_Iio, setIntegral_congr_set Iio_ae_eq_Iic,
          integral_sub hgf_int.integrableOn (hf_int.integrableOn.const_mul _),
          MeasureTheory.integral_const_mul, etaMinus3_apply, effCDF_def, ← hy0_eq]
        ring
      rw [hint_eq]
      have hL_star : leftSlopeLim Pstar < (m : EReal) :=
        ((by rw [compatLeftLim_def, ← hPj]; exact le_iSup (leftSlopeLim ∘ P) j0 :
          leftSlopeLim Pstar ≤ compatLeftLim P)).trans_lt hmL
      have hR_star : (m : EReal) < rightSlopeLim Pstar :=
        hmR.trans_le (by rw [compatRightLim_def, ← hPj]; exact iInf_le (rightSlopeLim ∘ P) j0)
      rcases lt_or_ge m (limUnder (𝓝[<] 0) p) with hm_M | hm_M
      · obtain ⟨ξ, hξ, hξ_d⟩ := exists_neg_deriv_eq_of_mem_Ioo hK hγc hAdm_star hL_star
          (EReal.coe_lt_coe_iff.mpr (hLimL ▸ hm_M))
        have hpξ : p ξ = m := by
          have := EReal.coe_eq_coe_iff.mp hξ_d
          rwa [deriv_integral_odeSol hsm hcd hξ.ne] at this
        have hξ_inv : (marginalInv Pstar (m : EReal)).toReal = ξ := by
          rw [← hpξ, hInv ξ hξ.ne]
        rw [hξ_inv, ← hpξ]
        exact etaMinus3_le_diag_of_neg hB hG hf2_int hp hFOli hx_mem hξ
      · rcases le_or_gt m (limUnder (𝓝[>] 0) p) with hm_P | hm_P
        · have h0_inv : (marginalInv Pstar (m : EReal)).toReal = 0 :=
            toReal_marginalInv_eq_zero_of_mem_Icc hK hγc hAdm_star ⟨hLimL ▸ hm_M, hLimR ▸ hm_P⟩
          rw [h0_inv]
          exact etaMinus3_zero_le_diag hB hG hf2_int hp hFOli hx_mem hm_M
        · obtain ⟨ξ, hξ, hξ_d⟩ := exists_pos_deriv_eq_of_mem_Ioo hK hγc hAdm_star
            (EReal.coe_lt_coe_iff.mpr (hLimR ▸ hm_P)) hR_star
          have hpξ : p ξ = m := by
            have := EReal.coe_eq_coe_iff.mp hξ_d
            rwa [deriv_integral_odeSol hsm hcd hξ.ne'] at this
          have hξ_inv : (marginalInv Pstar (m : EReal)).toReal = ξ := by
            rw [← hpξ, hInv ξ hξ.ne']
          rw [hξ_inv, ← hpξ]
          exact etaMinus3_le_diag_of_pos hB hG hf2_int hp hFOli hx_mem hξ
    · have hm_lt_R1 : (m : EReal) < rightSlopeLim P1 :=
        deriv_lt_rightSlopeLim hK hγc hAdm_1 hx_mem.ne
      have hr_star_le : rightSlopeLim Pstar ≤ (m : EReal) := by
        have hmin : min (rightSlopeLim P1) (rightSlopeLim Pstar) ≤ compatRightLim P := by
          rw [compatRightLim_def]
          exact le_iInf fun k ↦ by
            dsimp only [P]; split_ifs <;> [exact min_le_left _ _; exact min_le_right _ _]
        exact (min_le_iff.mp (hmin.trans hmR)).elim
          (fun h ↦ absurd hm_lt_R1 (not_lt_of_ge h)) id
      have hr_top : rightSlopeLim Pstar < ⊤ := hr_star_le.trans_lt (EReal.coe_lt_top m)
      have hr_bot : ⊥ < rightSlopeLim Pstar :=
        (EReal.bot_lt_coe _).trans (deriv_lt_rightSlopeLim hK hγc hAdm_star one_ne_zero)
      have hr_coe : ((rightSlopeLim Pstar).toReal : EReal) = rightSlopeLim Pstar :=
        EReal.coe_toReal hr_top.ne hr_bot.ne'
      have hr_le_m : (rightSlopeLim Pstar).toReal ≤ m :=
        EReal.coe_le_coe_iff.mp (hr_coe.symm ▸ hr_star_le)
      have h_all : ∀ y, nOfY y < x := fun y ↦ by
        by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have him : x ∈ (fun z ↦ optTradeHet K γc P z k0) ''
              {z | optTradeHet K γc P z k0 ≠ 0} :=
            ⟨y, by simpa [heq] using hx_mem.ne, heq.symm⟩
          rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
          simp only [k0, ↓reduceIte] at him
          exact absurd (hmR.trans_lt him.2.2) (lt_irrefl _)
        · let n := optTradeHet K γc P y; let t := n k0 - x
          have ht : 0 < t := sub_pos.mpr hlt
          let n' := Function.update (Function.update n k0 x) j0 (n j0 + t)
          have hsum_eq : ∑ j : Fin K, n' j = ∑ j : Fin K, n j := by
            rw [sum_update_gen (fun _ z ↦ z), Function.update_of_ne hj0_ne,
              sum_update_gen (fun _ z ↦ z)]; dsimp [t]; ring
          have hP_diff : ∑ j : Fin K, P j (n' j) - ∑ j : Fin K, P j (n j) =
              (Pstar (n j0 + t) - Pstar (n j0)) - (P1 (n k0) - P1 x) := by
            rw [sum_update_gen P, Function.update_of_ne hj0_ne, sum_update_gen P, hP0, hPj]; ring
          have hP1_lt : m * t < P1 (n k0) - P1 x := by
            have hsc := ((isAdmissible_two_le_iff hK hγc).mp hAdm_1).2
            have hs := hsc.deriv_lt_slope (mem_univ x) (mem_univ (n k0)) hlt
              (hAdm_1.isPriceSchedule.differentiableAt hx_mem.ne)
            rw [slope_def_field, lt_div_iff₀ ht] at hs; exact hs
          have hPs_le : Pstar (n j0 + t) - Pstar (n j0) ≤ (rightSlopeLim Pstar).toReal * t :=
            (priceSchedule_sub_le_of_deriv_le hAdm_star.isPriceSchedule (fun c hc ↦
              EReal.coe_le_coe_iff.mp
                (hr_coe.symm ▸ (deriv_lt_rightSlopeLim hK hγc hAdm_star hc).le))
              (show n j0 ≤ n j0 + t by linarith)).trans_eq (by ring)
          have hpay_lt : clientPayoff K γc P y n < clientPayoff K γc P y n' := by
            have hcp : clientPayoff K γc P y n' - clientPayoff K γc P y n =
                (P1 (n k0) - P1 x) - (Pstar (n j0 + t) - Pstar (n j0)) := by
              simp only [clientPayoff_apply, hsum_eq]; linarith
            linarith [mul_le_mul_of_nonneg_right hr_le_m ht.le]
          exact absurd (isMaxOn_optTradeHet hK hγc hcomp y (mem_univ n')) (not_le_of_gt hpay_lt)
      have hint_eq : (∫ y, if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
          (γd * x - m) * (∫ u, f u) + ∫ u, g u * f u := by
        rw [show (fun y ↦ if nOfY y < x ∧ x < 0 then (g y - (m - γd * x)) * f y else 0) =
            fun y ↦ g y * f y - (m - γd * x) * f y from funext fun y ↦ by
          simp only [h_all y, hx_mem, and_self, ↓reduceIte]; ring,
          integral_sub hgf_int (hf_int.const_mul _), MeasureTheory.integral_const_mul]; ring
      rw [hint_eq]
      have hf_nn : 0 ≤ ∫ u, f u := integral_nonneg fun u ↦ (hf_pos u).le
      have hcmp : (γd * x - m) * (∫ u, f u) + ∫ u, g u * f u ≤
          (γd * x - (rightSlopeLim Pstar).toReal) * (∫ u, f u) + ∫ u, g u * f u := by
        nlinarith
      rw [hRstar] at hcmp hr_top
      exact hcmp.trans (etaMinus3_rlim_le_diag hB hG hf2_int hp hFOli hx_mem hr_top)

private lemma pos_integrand_le_etaPlus3_diag {K : ℕ} {γc γd : ℝ} {f g p P1 : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p) (hAdm_1 : IsAdmissible K γc P1)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦
      if k.1 = 0 then P1 else fun n ↦ ∫ x in (0 : ℝ)..n, p x)) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    let P : Fin K → ℝ → ℝ := fun k ↦ if k.1 = 0 then P1 else Pstar
    let nOfY : ℝ → ℝ := fun y ↦ optTradeHet K γc P y ⟨0, by
      have := (odeBarrierHypotheses_iff.mp hB).1; omega⟩
    ∀ x ∈ Set.Ioi 0, (∫ y, if 0 < x ∧ x < nOfY y then
        ((deriv P1 x - γd * x) - g y) * f y else 0) ≤ etaPlus3 K γc γd f g x x (p x) := by
  intro Pstar P nOfY x hx
  rcases odeBarrierHypotheses_iff.mp hB with
    ⟨hK, hγc, _, _, _, _, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  have hG : AssG g := assG_of_barrier hB
  rcases assG_iff.mp hG with ⟨_, Cg, _, hCg⟩
  have hf1_int : Integrable (fun y ↦ |y| * f y) volume := (hf_int.add hf2_int).mono'
    (continuous_abs.mul hf_cd.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      nlinarith [sq_nonneg (|y| - 1), sq_abs y, (hf_pos y).le])
  have hgf_int : Integrable (fun y ↦ g y * f y) volume := ((hf_int.add hf1_int).const_mul Cg).mono'
    (hg_cd.continuous.mul hf_cd.continuous).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_pos y).le, Pi.add_apply]
      exact (mul_le_mul_of_nonneg_right (hCg y) (hf_pos y).le).trans_eq (by ring))
  let k0 : Fin K := ⟨0, by omega⟩; let j0 : Fin K := ⟨1, by omega⟩
  have hj0_ne : j0 ≠ k0 := fun h ↦ by have := congrArg Fin.val h; simp [j0, k0] at this
  have hP0 : P k0 = P1 := by simp [P, k0]
  have hPj : P j0 = Pstar := by simp [P, j0]
  have hAdm_star := isAdmissible_integral_odeSol hK hγc hp
  rcases isOligopolyODESol_iff.mp hp with ⟨hsm, hcd, _⟩
  obtain ⟨hLimL, hLimR, hLstar, hRstar, hInv⟩ := odeSol_integral_limits_and_marginalInv hK hγc hp
  have hx_mem : 0 < x := mem_Ioi.mp hx
  let m : ℝ := deriv P1 x
  rcases le_or_gt (compatRightLim P) (m : EReal) with hmR | hmR
  · have h_not : ∀ y, ¬(x < nOfY y) := fun y hny ↦ by
      have hne : nOfY y ≠ 0 := (hx_mem.trans hny).ne'
      have him : nOfY y ∈ (fun z ↦ optTradeHet K γc P z k0) ''
          {z | optTradeHet K γc P z k0 ≠ 0} := ⟨y, hne, rfl⟩
      rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
      have hlt_d := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm_1 hx_mem.ne' hne hny
      simp only [k0, ↓reduceIte] at him
      exact absurd ((EReal.coe_lt_coe_iff.mpr hlt_d).trans him.2.2) (not_lt_of_ge hmR)
    rw [show (fun y ↦ if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
        fun _ ↦ 0 from funext fun y ↦ by simp [h_not y], MeasureTheory.integral_zero]
    exact etaPlus3_diag_nonneg hB hG hf2_int hp hx_mem
  · rcases lt_or_ge (compatLeftLim P) (m : EReal) with hmL | hmL
    · let y0 : ℝ := oliEffY K γc Pstar x m
      have hcan : nOfY y0 = x := by
        have him : x ∈ {n : ℝ | n ≠ 0 ∧ compatLeftLim P < ((deriv (P k0) n : ℝ) : EReal) ∧
            ((deriv (P k0) n : ℝ) : EReal) < compatRightLim P} := by
          rw [hP0]; exact ⟨hx_mem.ne', hmL, hmR⟩
        rw [← image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
        rcases him with ⟨y, hy_ne, hy_eq⟩
        have hfoc := optTradeHet_foc_erase hK hγc hcomp (y := y) (k := k0) hy_ne
        have hsum : ∑ j ∈ Finset.univ.erase k0,
            (marginalInv (P j) ((m : ℝ) : EReal)).toReal =
            ((K : ℝ) - 1) * (marginalInv Pstar ((m : ℝ) : EReal)).toReal := by
          have hcon : ∀ j ∈ Finset.univ.erase k0, P j = Pstar := fun j hj ↦ by
            have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
            simp [P, hj0]
          rw [Finset.sum_congr rfl fun j hj ↦ by rw [hcon j hj]]
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
            Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        dsimp only at hy_eq
        simp only [k0, ↓reduceIte] at hfoc
        rw [hy_eq, hsum] at hfoc
        have hy_val : y = y0 := by
          dsimp only [y0, m]; rw [oliEffY_apply, hfoc]; ring
        exact hy_val ▸ hy_eq
      have h_eq (y : ℝ) : x < nOfY y ↔ y0 < y := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_contra! hle
          linarith [(monotone_optTradeHet hK hγc hcomp k0 hle).trans_eq hcan]
        · have hy_pos : 0 < nOfY y := hx_mem.trans_le (hcan.symm.trans_le
            (monotone_optTradeHet hK hγc hcomp k0 h.le))
          have hlt := strictMonoOn_optTradeHet_tradeSet hK hγc hcomp k0
            (by change nOfY y0 ≠ 0; rw [hcan]; exact hx_mem.ne') hy_pos.ne' h
          change nOfY y0 < nOfY y at hlt; rwa [hcan] at hlt
      have hint_eq : (∫ y, if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
          etaPlus3 K γc γd f g x ((marginalInv Pstar (m : EReal)).toReal) m := by
        rw [show (fun y ↦ if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
            (Ioi y0).indicator (fun y ↦ (m - γd * x) * f y - g y * f y) from funext fun y ↦ by
          by_cases hy : y0 < y
          · simp only [Set.indicator_of_mem (mem_Ioi.mpr hy), hx_mem, (h_eq y).mpr hy,
              and_self, ↓reduceIte]; ring
          · simp only [Set.indicator_of_notMem (mem_Ioi.not.mpr hy),
              show ¬(0 < x ∧ x < nOfY y) from fun h ↦ hy ((h_eq y).mp h.2), ↓reduceIte]]
        have hy0_eq : y0 = effY3 K γc x (marginalInv Pstar (m : EReal)).toReal m := by
          dsimp only [y0]; rw [oliEffY_apply, effY3_apply]
        rw [MeasureTheory.integral_indicator measurableSet_Ioi,
          integral_sub (hf_int.integrableOn.const_mul _) hgf_int.integrableOn,
          MeasureTheory.integral_const_mul, etaPlus3_apply, effSurvival_def, ← hy0_eq]
      rw [hint_eq]
      have hL_star : leftSlopeLim Pstar < (m : EReal) :=
        ((by rw [compatLeftLim_def, ← hPj]; exact le_iSup (leftSlopeLim ∘ P) j0 :
          leftSlopeLim Pstar ≤ compatLeftLim P)).trans_lt hmL
      have hR_star : (m : EReal) < rightSlopeLim Pstar :=
        hmR.trans_le (by rw [compatRightLim_def, ← hPj]; exact iInf_le (rightSlopeLim ∘ P) j0)
      rcases lt_or_ge (limUnder (𝓝[>] 0) p) m with hm_P | hm_P
      · obtain ⟨ξ, hξ, hξ_d⟩ := exists_pos_deriv_eq_of_mem_Ioo hK hγc hAdm_star
          (EReal.coe_lt_coe_iff.mpr (hLimR ▸ hm_P)) hR_star
        have hpξ : p ξ = m := by
          have := EReal.coe_eq_coe_iff.mp hξ_d
          rwa [deriv_integral_odeSol hsm hcd hξ.ne'] at this
        have hξ_inv : (marginalInv Pstar (m : EReal)).toReal = ξ := by
          rw [← hpξ, hInv ξ hξ.ne']
        rw [hξ_inv, ← hpξ]
        exact etaPlus3_le_diag_of_pos hB hG hf2_int hp hFOli hx_mem hξ
      · rcases le_or_gt (limUnder (𝓝[<] 0) p) m with hm_M | hm_M
        · have h0_inv : (marginalInv Pstar (m : EReal)).toReal = 0 :=
            toReal_marginalInv_eq_zero_of_mem_Icc hK hγc hAdm_star ⟨hLimL ▸ hm_M, hLimR ▸ hm_P⟩
          rw [h0_inv]
          exact etaPlus3_zero_le_diag hB hG hf2_int hp hFOli hx_mem hm_P
        · obtain ⟨ξ, hξ, hξ_d⟩ := exists_neg_deriv_eq_of_mem_Ioo hK hγc hAdm_star hL_star
            (EReal.coe_lt_coe_iff.mpr (hLimL ▸ hm_M))
          have hpξ : p ξ = m := by
            have := EReal.coe_eq_coe_iff.mp hξ_d
            rwa [deriv_integral_odeSol hsm hcd hξ.ne] at this
          have hξ_inv : (marginalInv Pstar (m : EReal)).toReal = ξ := by
            rw [← hpξ, hInv ξ hξ.ne]
          rw [hξ_inv, ← hpξ]
          exact etaPlus3_le_diag_of_neg hB hG hf2_int hp hFOli hx_mem hξ
    · have hL1_lt_m : leftSlopeLim P1 < (m : EReal) :=
        leftSlopeLim_lt_deriv hK hγc hAdm_1 hx_mem.ne'
      have hl_star_ge : (m : EReal) ≤ leftSlopeLim Pstar := by
        have hmax : compatLeftLim P ≤ max (leftSlopeLim P1) (leftSlopeLim Pstar) := by
          rw [compatLeftLim_def]
          exact iSup_le fun k ↦ by
            dsimp only [P]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
        exact (le_max_iff.mp (hmL.trans hmax)).elim
          (fun h ↦ absurd hL1_lt_m (not_lt_of_ge h)) id
      have hl_bot : ⊥ < leftSlopeLim Pstar := (EReal.bot_lt_coe m).trans_le hl_star_ge
      have hl_top : leftSlopeLim Pstar < ⊤ :=
        (leftSlopeLim_lt_deriv hK hγc hAdm_star (by norm_num : (-1 : ℝ) ≠ 0)).trans
          (EReal.coe_lt_top _)
      have hl_coe : ((leftSlopeLim Pstar).toReal : EReal) = leftSlopeLim Pstar :=
        EReal.coe_toReal hl_top.ne hl_bot.ne'
      have hm_le_l : m ≤ (leftSlopeLim Pstar).toReal :=
        EReal.coe_le_coe_iff.mp (hl_coe.symm ▸ hl_star_ge)
      have h_all : ∀ y, x < nOfY y := fun y ↦ by
        by_contra! hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have him : x ∈ (fun z ↦ optTradeHet K γc P z k0) ''
              {z | optTradeHet K γc P z k0 ≠ 0} :=
            ⟨y, show optTradeHet K γc P y k0 ≠ 0 from by
              change nOfY y ≠ 0; rw [heq]; exact hx_mem.ne', heq⟩
          rw [image_optTradeHet_tradeSet_eq_deriv hK hγc hcomp k0] at him
          simp only [k0, ↓reduceIte] at him
          exact absurd (him.2.1.trans_le hmL) (lt_irrefl _)
        · let n := optTradeHet K γc P y; let t := x - n k0
          have ht : 0 < t := sub_pos.mpr hlt
          let n' := Function.update (Function.update n k0 x) j0 (n j0 - t)
          have hsum_eq : ∑ j : Fin K, n' j = ∑ j : Fin K, n j := by
            rw [sum_update_gen (fun _ z ↦ z), Function.update_of_ne hj0_ne,
              sum_update_gen (fun _ z ↦ z)]; dsimp [t]; ring
          have hP_diff : ∑ j : Fin K, P j (n' j) - ∑ j : Fin K, P j (n j) =
              (P1 x - P1 (n k0)) - (Pstar (n j0) - Pstar (n j0 - t)) := by
            rw [sum_update_gen P, Function.update_of_ne hj0_ne, sum_update_gen P, hP0, hPj]; ring
          have hP1_lt : P1 x - P1 (n k0) < m * t := by
            have hsc := ((isAdmissible_two_le_iff hK hγc).mp hAdm_1).2
            have hs := hsc.slope_lt_deriv (mem_univ (n k0)) (mem_univ x) hlt
              (hAdm_1.isPriceSchedule.differentiableAt hx_mem.ne')
            rw [slope_def_field, div_lt_iff₀ ht] at hs; exact hs
          have hPs_ge : (leftSlopeLim Pstar).toReal * t ≤ Pstar (n j0) - Pstar (n j0 - t) := by
            have h1 := priceSchedule_le_sub_of_le_deriv hAdm_star.isPriceSchedule (fun c hc ↦
              EReal.coe_le_coe_iff.mp
                (hl_coe.symm ▸ (leftSlopeLim_lt_deriv hK hγc hAdm_star hc).le))
              (show n j0 - t ≤ n j0 by linarith)
            rwa [sub_sub_cancel] at h1
          have hpay_lt : clientPayoff K γc P y n < clientPayoff K γc P y n' := by
            have hcp : clientPayoff K γc P y n' - clientPayoff K γc P y n =
                (Pstar (n j0) - Pstar (n j0 - t)) - (P1 x - P1 (n k0)) := by
              simp only [clientPayoff_apply, hsum_eq]; linarith
            linarith [mul_le_mul_of_nonneg_right hm_le_l ht.le]
          exact absurd (isMaxOn_optTradeHet hK hγc hcomp y (mem_univ n')) (not_le_of_gt hpay_lt)
      have hint_eq : (∫ y, if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
          (m - γd * x) * (∫ u, f u) - ∫ u, g u * f u := by
        rw [show (fun y ↦ if 0 < x ∧ x < nOfY y then ((m - γd * x) - g y) * f y else 0) =
            fun y ↦ (m - γd * x) * f y - g y * f y from funext fun y ↦ by
          simp only [h_all y, hx_mem, and_self, ↓reduceIte]; ring,
          integral_sub (hf_int.const_mul _) hgf_int, MeasureTheory.integral_const_mul]
      rw [hint_eq]
      have hf_nn : 0 ≤ ∫ u, f u := integral_nonneg fun u ↦ (hf_pos u).le
      have hcmp : (m - γd * x) * (∫ u, f u) - ∫ u, g u * f u ≤
          ((leftSlopeLim Pstar).toReal - γd * x) * (∫ u, f u) - ∫ u, g u * f u := by
        nlinarith
      rw [hLstar] at hcmp hl_bot
      exact hcmp.trans (etaPlus3_llim_le_diag hB hG hf2_int hp hFOli hx_mem hl_bot)

private lemma dealerPayoffOli_le_self_of_barrier_norm {K : ℕ} {γc γd : ℝ} {f g p P1 : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf_one : ∫ y, f y = 1) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hp : IsOligopolyODESol K γc γd f g p) (hFOli : AssFOli γc γd f g p)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦
      if k.1 = 0 then P1 else fun n ↦ ∫ x in (0 : ℝ)..n, p x)) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    dealerPayoffOli K γc γd f g Pstar P1 ≤ dealerPayoffOli K γc γd f g Pstar Pstar := by
  intro Pstar
  rcases odeBarrierHypotheses_iff.mp hB with ⟨hK, hγc, _⟩
  have hG := assG_of_barrier hB
  have hMon := assMon_of_barrier hB hf_one hf2_int
  have hAdm_star := isAdmissible_integral_odeSol hK hγc hp
  have hAdm_1 : IsAdmissible K γc P1 := by
    simpa using (areCompatible_iff.mp hcomp).1 ⟨0, by omega⟩
  obtain ⟨hsm, hcd, _⟩ := isOligopolyODESol_iff.mp hp
  have hInv := (odeSol_integral_limits_and_marginalInv hK hγc hp).2.2.2.2
  obtain ⟨_, hdiag_neg_int, hdiag_pos_int, hpay_star⟩ := dealerPayoffOli_eq_fubini (γd := γd)
    hK hγc hG hMon hAdm_star hAdm_star rfl rfl
  obtain ⟨h1_neg_int, h1_pos_int, hpay_1⟩ :=
    fubini_split_of_compat (γd := γd) hK hγc hG hMon hAdm_1 hcomp
  have h_neg_congr : ∀ x ∈ Set.Iio (0 : ℝ),
      oliEtaMinus K γc γd f g Pstar x (deriv Pstar x) = etaMinus3 K γc γd f g x x (p x) :=
    fun x hx ↦ by
      have hne := (mem_Iio.mp hx).ne
      have hd : deriv Pstar x = p x := deriv_integral_odeSol hsm hcd hne
      have hy_eq : p x + γc * x + γc * ((K : ℝ) - 1) * x = p x + (K : ℝ) * γc * x := by ring
      dsimp only [Pstar] at hd ⊢
      rw [oliEtaMinus_apply, oliEffY_apply, hd, hInv x hne, etaMinus3_apply, effY3_diag, hy_eq]
  have h_pos_congr : ∀ x ∈ Set.Ioi (0 : ℝ),
      oliEtaPlus K γc γd f g Pstar x (deriv Pstar x) = etaPlus3 K γc γd f g x x (p x) :=
    fun x hx ↦ by
      have hne := (mem_Ioi.mp hx).ne'
      have hd : deriv Pstar x = p x := deriv_integral_odeSol hsm hcd hne
      have hy_eq : p x + γc * x + γc * ((K : ℝ) - 1) * x = p x + (K : ℝ) * γc * x := by ring
      dsimp only [Pstar] at hd ⊢
      rw [oliEtaPlus_apply, oliEffY_apply, hd, hInv x hne, etaPlus3_apply, effY3_diag, hy_eq]
  have hdiag_neg_int' : IntegrableOn (fun x ↦ etaMinus3 K γc γd f g x x (p x)) (Set.Iio 0) :=
    hdiag_neg_int.congr_fun h_neg_congr measurableSet_Iio
  have hdiag_pos_int' : IntegrableOn (fun x ↦ etaPlus3 K γc γd f g x x (p x)) (Set.Ioi 0) :=
    hdiag_pos_int.congr_fun h_pos_congr measurableSet_Ioi
  have hneg_le : (∫ x in Set.Iio 0, ∫ y, if optTradeHet K γc (fun k : Fin K ↦
        if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩ < x ∧ x < 0
      then (g y - (deriv P1 x - γd * x)) * f y else 0) ≤
      ∫ x in Set.Iio 0, oliEtaMinus K γc γd f g Pstar x (deriv Pstar x) := by
    rw [setIntegral_congr_fun measurableSet_Iio h_neg_congr]
    exact setIntegral_mono_on h1_neg_int hdiag_neg_int' measurableSet_Iio
      (neg_integrand_le_etaMinus3_diag hB hf2_int hp hFOli hAdm_1 hcomp)
  have hpos_le : (∫ x in Set.Ioi 0, ∫ y, if 0 < x ∧ x < optTradeHet K γc (fun k : Fin K ↦
        if k.1 = 0 then P1 else Pstar) y ⟨0, by omega⟩
      then ((deriv P1 x - γd * x) - g y) * f y else 0) ≤
      ∫ x in Set.Ioi 0, oliEtaPlus K γc γd f g Pstar x (deriv Pstar x) := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_pos_congr]
    exact setIntegral_mono_on h1_pos_int hdiag_pos_int' measurableSet_Ioi
      (pos_integrand_le_etaPlus3_diag hB hf2_int hp hFOli hAdm_1 hcomp)
  rw [hpay_1, hpay_star, EReal.coe_le_coe_iff]
  linarith

/-- **Global payoff dominance (`July26.tex:1120-1279`)**: under `ODEBarrierHypotheses`,
`y² f ∈ L¹`, and `AssFOli`, no compatible unilateral deviation `P₁` improves dealer 1's payoff
over `P_*(n) = ∫_0^n p(x) dx`. -/
private theorem dealerPayoffOli_le_self_of_barrier {K : ℕ} {γc γd : ℝ} {f g p P1 : ℝ → ℝ}
    {δ Cg Cf : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume) (hp : IsOligopolyODESol K γc γd f g p)
    (hFOli : AssFOli γc γd f g p)
    (hcomp : AreCompatible K γc (fun k : Fin K ↦
      if k.1 = 0 then P1 else fun n ↦ ∫ x in (0 : ℝ)..n, p x)) :
    let Pstar : ℝ → ℝ := fun n ↦ ∫ x in (0 : ℝ)..n, p x
    dealerPayoffOli K γc γd f g Pstar P1 ≤ dealerPayoffOli K γc γd f g Pstar Pstar := by
  obtain ⟨hc, hf1_one, hf1_sq, _, _, _, _, hB1, hp1, hFOli1⟩ := scale_barrier_props hB hf2_int
  have hle := dealerPayoffOli_le_self_of_barrier_norm hB1 hf1_one hf1_sq (hp1 hp) (hFOli1 hFOli)
    hcomp
  exact dealerPayoffOli_smul_pos_le (inv_pos.mpr hc) hle

end GlobalOptimality

private lemma extIntegral_eq_of_integrable {φ : ℝ → ℝ} (hφ : Integrable φ volume) :
    LiqProvision.Oligopoly.extIntegral φ = (∫ y, φ y : ℝ) := by
  have hpos_int : Integrable (fun y => max (φ y) 0) volume := hφ.pos_part
  have hneg_int : Integrable (fun y => max (-φ y) 0) volume := hφ.neg.pos_part
  have hlt_neg : (∫⁻ y, ENNReal.ofReal (-φ y)) < ⊤ := by
    have h1 := hneg_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at h1
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) h1
    by_cases h : 0 ≤ -φ y
    · rw [max_eq_left h, Real.enorm_eq_ofReal h]
    · push Not at h; rw [ENNReal.ofReal_of_nonpos h.le]; exact bot_le
  have hlt_pos : (∫⁻ y, ENNReal.ofReal (φ y)) < ⊤ := by
    have h1 := hpos_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at h1
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) h1
    by_cases h : 0 ≤ φ y
    · rw [max_eq_left h, Real.enorm_eq_ofReal h]
    · push Not at h; rw [ENNReal.ofReal_of_nonpos h.le]; exact bot_le
  unfold LiqProvision.Oligopoly.extIntegral
  rw [if_pos hlt_neg]
  have heq_pos : ((∫⁻ y, ENNReal.ofReal (φ y) : ENNReal) : EReal) = ((∫ y, max (φ y) 0 : ℝ) : EReal) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hpos_int (ae_of_all _ fun y => show (0 : ℝ) ≤ max (φ y) 0 from le_max_right _ _)
    have h2 : (∫⁻ y, ENNReal.ofReal (max (φ y) 0)) = ∫⁻ y, ENNReal.ofReal (φ y) :=
      lintegral_congr fun y => by
        by_cases h : 0 ≤ φ y
        · rw [max_eq_left h]
        · push Not at h; rw [max_eq_right h.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h.le]
    have hnn : 0 ≤ ∫ y, max (φ y) 0 := integral_nonneg fun y => le_max_right (φ y) 0
    rw [← h2, ← h1, EReal.coe_ennreal_ofReal, max_eq_left hnn]
  have heq_neg : ((∫⁻ y, ENNReal.ofReal (-φ y) : ENNReal) : EReal) = ((∫ y, max (-φ y) 0 : ℝ) : EReal) := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hneg_int (ae_of_all _ fun y => show (0 : ℝ) ≤ max (-φ y) 0 from le_max_right _ _)
    have h2 : (∫⁻ y, ENNReal.ofReal (max (-φ y) 0)) = ∫⁻ y, ENNReal.ofReal (-φ y) :=
      lintegral_congr fun y => by
        by_cases h : 0 ≤ -φ y
        · rw [max_eq_left h]
        · push Not at h; rw [max_eq_right h.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h.le]
    have hnn : 0 ≤ ∫ y, max (-φ y) 0 := integral_nonneg fun y => le_max_right (-φ y) 0
    rw [← h2, ← h1, EReal.coe_ennreal_ofReal, max_eq_left hnn]
  rw [heq_pos, heq_neg, ← EReal.coe_sub, ← integral_sub hpos_int hneg_int]
  congr 1; refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rcases le_total 0 (φ y) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]



theorem theorem_3_11_existence_impl (M : LiqProvision.Oligopoly.Params)
    (hS : M.Standing) (h21 : M.Assumption21) (h37 : M.Assumption37)
    (p : ℝ → ℝ) (hp : LiqProvision.Oligopoly.IsODESol M p)
    (h310 : LiqProvision.Oligopoly.Assumption310 M p) :
    LiqProvision.Oligopoly.IsSymNE M (fun n => ∫ x in (0 : ℝ)..n, p x) := by
  obtain ⟨hf_pos, hf_cont, hf_int, hf2_int, hg_cd, hg_lin⟩ :=
    LiqProvThm311ExCore.dens_props_of_standing M hS h21
  have hG : AssG (LiqProvision.Oligopoly.condMean M) := assG_iff.mpr ⟨hg_cd, hg_lin⟩
  obtain ⟨δ, Cf, hB⟩ := params_satisfies_barrier_hypotheses M hS h21 h37
  have hK : 2 ≤ M.K := hS.1
  have hγc : 0 < M.γc := hS.2.1
  have hKpos : 0 < M.K := by omega
  have harg : ∀ n, LiqProvision.Oligopoly.odeArg M p n = p n + (M.K : ℝ) * M.γc * n :=
    fun n => by unfold LiqProvision.Oligopoly.odeArg; ring
  have hcore : ∀ n, LiqProvision.Oligopoly.odeCore M p n =
      odeNumA M.K M.γc M.γd (LiqProvision.Oligopoly.condMean M) n (p n) := fun n => by
    unfold LiqProvision.Oligopoly.odeCore odeNumA; rw [harg]
  have hnum : ∀ n, LiqProvision.Oligopoly.odeNum M p n =
      ((M.K : ℝ) - 1) * M.γc * odeNumA M.K M.γc M.γd (LiqProvision.Oligopoly.condMean M) n (p n) := fun n => by
    unfold LiqProvision.Oligopoly.odeNum; rw [hcore]
  have hdenM : ∀ n, LiqProvision.Oligopoly.odeDenNeg M p n =
      odeDenMinus M.K M.γc M.γd (LiqProvision.Oligopoly.dens M) (LiqProvision.Oligopoly.condMean M) n (p n) := fun n => by
    unfold LiqProvision.Oligopoly.odeDenNeg odeDenMinus LiqProvision.Oligopoly.cdf effCDF; rw [harg, hcore]
  have hdenP : ∀ n, LiqProvision.Oligopoly.odeDenPos M p n =
      odeDenPlus M.K M.γc M.γd (LiqProvision.Oligopoly.dens M) (LiqProvision.Oligopoly.condMean M) n (p n) := fun n => by
    unfold LiqProvision.Oligopoly.odeDenPos odeDenPlus LiqProvision.Oligopoly.surv effSurvival; rw [harg, hcore]
  have hp' : IsOligopolyODESol M.K M.γc M.γd (LiqProvision.Oligopoly.dens M)
      (LiqProvision.Oligopoly.condMean M) p := by
    refine isOligopolyODESol_iff.mpr ⟨hp.1, hp.2.1, ?_, ?_⟩
    · intro n hn; have := hp.2.2.1 n hn; rwa [hdenM, hnum] at this
    · intro n hn; have := hp.2.2.2 n hn; rwa [hdenP, hnum] at this
  obtain ⟨_, _, _, p0M, p0P, hp0M, hp0P, _⟩ := odeSol_barrier_enclosure hB hp'
  have hFOli : AssFOli M.γc M.γd (LiqProvision.Oligopoly.dens M)
      (LiqProvision.Oligopoly.condMean M) p := by
    rw [assFOli_def, hp0M.limUnder_eq, hp0P.limUnder_eq]
    exact ⟨h310.1 p0M hp0M, h310.2 p0P hp0P⟩
  let Pstar : ℝ → ℝ := fun n => ∫ x in (0 : ℝ)..n, p x
  have hAdm_iff : ∀ Q : ℝ → ℝ, LiqProvision.Oligopoly.Admissible M Q ↔ IsAdmissible M.K M.γc Q := fun Q => by
    unfold LiqProvision.Oligopoly.Admissible IsAdmissible LiqProvision.Oligopoly.IsPriceSchedule IsPriceSchedule
    refine and_congr Iff.rfl (forall_congr' fun y => existsUnique_congr fun n => ?_)
    unfold LiqProvision.Oligopoly.IsClientMax LiqProvision.Oligopoly.clientObj IsMaxOn IsMaxFilter
      clientPayoffSym clientPayoff
    simp only [Filter.eventually_principal, mem_univ, forall_true_left]
  have hAdm_star : IsAdmissible M.K M.γc Pstar := isAdmissible_integral_odeSol hK hγc hp'
  refine ⟨(hAdm_iff Pstar).mpr hAdm_star, fun P1 hCompM r r' hr hr' k hk => ?_⟩
  have hk0 : k = ⟨0, hKpos⟩ := Fin.ext hk
  subst hk0
  have hComp : AreCompatible M.K M.γc (fun j : Fin M.K => if j.1 = 0 then P1 else Pstar) := by
    refine areCompatible_iff.mpr ⟨fun j => (hAdm_iff _).mp (hCompM.1 j), ?_⟩
    obtain ⟨y, n, hn⟩ := hCompM.2
    refine ⟨y, n, fun n' _ => hn n'⟩
  have hCompP : AreCompatible M.K M.γc (fun j : Fin M.K => if j.1 = 0 then Pstar else Pstar) := by
    have h1 := areCompatible_const_of_isAdmissible hK hγc hAdm_star
    simpa only [ite_self] using h1
  have hr_eq : ∀ y, r y = optTradeHet M.K M.γc (fun j : Fin M.K => if j.1 = 0 then P1 else Pstar) y := fun y =>
    eq_optTradeHet_of_isMaxOn hK hγc hComp fun n' _ => hr y n'
  have hr'_eq : ∀ y, r' y = optTradeHet M.K M.γc (fun j : Fin M.K => if j.1 = 0 then Pstar else Pstar) y := fun y =>
    eq_optTradeHet_of_isMaxOn hK hγc hCompP fun n' _ => hr' y n'
  have hint1 := integrable_dealerPayoffOli_aux (γd := M.γd) hK hγc hG hf_pos hf_cont hf_int hf2_int hComp
  have hint0 := integrable_dealerPayoffOli_aux (γd := M.γd) hK hγc hG hf_pos hf_cont hf_int hf2_int hCompP
  have hle := dealerPayoffOli_le_self_of_barrier hB hf2_int hp' hFOli hComp
  simp only [dealerPayoffOli_def, dif_pos hKpos] at hle
  rw [payoffEReal_of_integrable hint1, payoffEReal_of_integrable hint0] at hle
  have hdv1 : LiqProvision.Oligopoly.dealerValue M P1 (fun y => r y ⟨0, hKpos⟩) =
      ((∫ y, (P1 (optTradeHet M.K M.γc (fun j : Fin M.K => if j.1 = 0 then P1 else Pstar) y ⟨0, hKpos⟩) -
        LiqProvision.Oligopoly.condMean M y *
          optTradeHet M.K M.γc (fun j : Fin M.K => if j.1 = 0 then P1 else Pstar) y ⟨0, hKpos⟩ -
        (M.γd / 2) *
          optTradeHet M.K M.γc (fun j : Fin M.K => if j.1 = 0 then P1 else Pstar) y ⟨0, hKpos⟩ ^ 2) *
        LiqProvision.Oligopoly.dens M y : ℝ) : EReal) := by
    unfold LiqProvision.Oligopoly.dealerValue
    simp only [hr_eq]
    exact extIntegral_eq_of_integrable hint1
  have hdv0 : LiqProvision.Oligopoly.dealerValue M Pstar (fun y => r' y ⟨0, hKpos⟩) =
      ((∫ y, (Pstar (optTradeHet M.K M.γc (fun j : Fin M.K => if j.1 = 0 then Pstar else Pstar) y ⟨0, hKpos⟩) -
        LiqProvision.Oligopoly.condMean M y *
          optTradeHet M.K M.γc (fun j : Fin M.K => if j.1 = 0 then Pstar else Pstar) y ⟨0, hKpos⟩ -
        (M.γd / 2) *
          optTradeHet M.K M.γc (fun j : Fin M.K => if j.1 = 0 then Pstar else Pstar) y ⟨0, hKpos⟩ ^ 2) *
        LiqProvision.Oligopoly.dens M y : ℝ) : EReal) := by
    unfold LiqProvision.Oligopoly.dealerValue
    simp only [hr'_eq]
    exact extIntegral_eq_of_integrable hint0
  rw [hdv1, hdv0]
  exact hle

end LiqProvThm311Ex

open LiqProvision.Oligopoly

theorem solution (M : Params) (hS : M.Standing) (h21 : M.Assumption21)
    (h37 : M.Assumption37) (p : ℝ → ℝ) (hp : IsODESol M p) (h310 : Assumption310 M p) :
    IsSymNE M (fun n => ∫ x in (0 : ℝ)..n, p x) :=
  LiqProvThm311Ex.theorem_3_11_existence_impl M hS h21 h37 p hp h310

