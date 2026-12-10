-- Prove2me | solution 1 for LiqProvision.Oligopoly.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:03:33.552035+00:00
-- url     : https://prove2.me/submissions/e32468b4-1e88-4d9c-8568-75dd4f54d841

import Mathlib
import Definitions.hex_8b.hex_27.Def_LiqProvision_Oligopoly_Model

open Filter MeasureTheory Set Matrix
open scoped Topology ContDiff ENNReal

namespace LiqProvLem36Core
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

end LiqProvLem36Core

namespace LiqProvLem36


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

section VariationalPerturbation

private lemma strictConvexOn_of_isPriceSchedule_strictMonoOn_deriv {Q : ℝ → ℝ}
    (hQ : IsPriceSchedule Q) (hm : StrictMonoOn (deriv Q) ({0}ᶜ)) :
    StrictConvexOn ℝ Set.univ Q := by
  have hQ_neg : StrictConvexOn ℝ (Iic 0) Q :=
    (hm.mono fun _ (hx : _ ∈ interior (Iic 0)) ↦ by
      rw [interior_Iic] at hx; exact hx.ne).strictConvexOn_of_deriv
      (convex_Iic 0) hQ.continuous.continuousOn
  have hQ_pos : StrictConvexOn ℝ (Ici 0) Q :=
    (hm.mono fun _ (hx : _ ∈ interior (Ici 0)) ↦ by
      rw [interior_Ici] at hx; exact hx.ne').strictConvexOn_of_deriv
      (convex_Ici 0) hQ.continuous.continuousOn
  have hslope {t s : ℝ} (ht : t < 0) (hs : 0 < s) :
      (Q 0 - Q t) / (0 - t) < (Q s - Q 0) / (s - 0) := by
    obtain ⟨c₁, hc₁, h₁⟩ := exists_deriv_eq_slope Q ht hQ.continuous.continuousOn fun x hx ↦
      (hQ.differentiableAt hx.2.ne).differentiableWithinAt
    obtain ⟨c₂, hc₂, h₂⟩ := exists_deriv_eq_slope Q hs hQ.continuous.continuousOn fun x hx ↦
      (hQ.differentiableAt hx.1.ne').differentiableWithinAt
    exact h₁ ▸ h₂ ▸ hm hc₁.2.ne hc₂.1.ne' (hc₁.2.trans hc₂.1)
  refine strictConvexOn_of_slope_strict_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
  by_cases hz0 : z ≤ 0
  · exact hQ_neg.slope_strict_mono_adjacent (mem_Iic.mpr (by linarith)) hz0 hxy hyz
  by_cases hx0 : 0 ≤ x
  · exact hQ_pos.slope_strict_mono_adjacent hx0 (mem_Ici.mpr (by linarith)) hxy hyz
  push Not at hz0 hx0; rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h2 := hslope hy hz0; rw [sub_zero, div_lt_div_iff₀ (by linarith) hz0] at h2
    exact (hQ_neg.slope_strict_mono_adjacent (mem_Iic.mpr hx0.le) (mem_Iic.mpr le_rfl) hxy hy).trans
      (by rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  · exact hslope hx0 hz0
  · have h1 := hslope hx0 hy; rw [sub_zero, div_lt_div_iff₀ (by linarith) hy] at h1
    exact (show (Q y - Q x) / (y - x) < (Q y - Q 0) / (y - 0) by
      rw [sub_zero, div_lt_div_iff₀ (by linarith) hy]; nlinarith).trans
      (hQ_pos.slope_strict_mono_adjacent (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz0.le) hy hyz)

private lemma eq_zero_on_open_of_nonneg_integral_zero {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ U) (hnn : ∀ x ∈ U, 0 ≤ φ x) (hint : IntegrableOn φ U)
    (hzero : ∫ x in U, φ x = 0) : ∀ x ∈ U, φ x = 0 := by
  intro x hx; by_contra hne; have hpx : 0 < φ x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont x hx) (φ x / 2) (half_pos hpx)
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.mp hU x hx; let δ := min r s; have hδ := lt_min hr hs
  have hIoo : Ioo (x - δ / 2) (x + δ / 2) ⊆ Metric.ball x δ := fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsub := hIoo.trans ((Metric.ball_subset_ball (min_le_right _ _)).trans hsU)
  have h1 := setIntegral_mono_on (integrableOn_const (C := φ x / 2) (hs := measure_Ioo_lt_top.ne))
    (hint.mono_set hsub) measurableSet_Ioo fun y hy ↦ by
      have hd := hball (hsub hy) ((Metric.ball_subset_ball (min_le_left _ _)) (hIoo hy))
      rw [Real.dist_eq, abs_lt] at hd; linarith
  have h2 := setIntegral_mono_set hint (ae_restrict_of_forall_mem hU.measurableSet hnn)
    (Eventually.of_forall hsub)
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul] at h1
  have h2' : ∫ y in Ioo (x - δ / 2) (x + δ / 2), φ y ≤ ∫ y in U, φ y := h2
  nlinarith [mul_pos hδ (half_pos hpx)]

private lemma perturbation_admissible_and_limits {K : ℕ} {γc : ℝ} {Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hAdm : IsAdmissible K γc Pstar)
    {a b : ℝ} (hab : a < b) (hside : b < 0 ∨ 0 < a)
    (hpos_d : ∀ x ∈ Icc a b, 0 < deriv (deriv Pstar) x) :
    let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
    let P1 : ℝ → ℝ → ℝ := fun ε n ↦ Pstar n + ε * ∫ t in (0 : ℝ)..n, κ t
    (∀ x : ℝ, x ∉ Ioo a b → κ x = 0) ∧
      (∀ ε : ℝ, ∀ n ≠ 0, deriv (P1 ε) n = deriv Pstar n + ε * κ n) ∧
      ∃ ε' > (0 : ℝ), ∀ ε ∈ Icc (-ε') ε',
        IsAdmissible K γc (P1 ε) ∧
          leftSlopeLim (P1 ε) = leftSlopeLim Pstar ∧
          rightSlopeLim (P1 ε) = rightSlopeLim Pstar := by
  let pStar := deriv Pstar; have hPs := hAdm.isPriceSchedule
  have hp_mono := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm; have hp_cd := hPs.contDiffOn_deriv
  let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  let K_int : ℝ → ℝ := fun n ↦ ∫ t in (0 : ℝ)..n, κ t
  let P1 : ℝ → ℝ → ℝ := fun ε n ↦ Pstar n + ε * K_int n
  have hκ_zero : ∀ x : ℝ, x ∉ Ioo a b → κ x = 0 := fun x hx ↦ κ.zero_of_le_dist <| by
    change (b - a) / 2 ≤ dist x ((a + b) / 2)
    rw [Real.dist_eq]; by_contra! hlt; rw [abs_lt] at hlt; exact hx ⟨by linarith, by linarith⟩
  have hK_deriv (n : ℝ) : HasDerivAt K_int (κ n) n :=
    (κ.continuous.integral_hasStrictDerivAt 0 n).hasDerivAt
  have hK_cd : ContDiff ℝ 2 K_int := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hK_deriv x).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [show deriv K_int = κ from funext fun x ↦ (hK_deriv x).deriv]
    exact (κ.contDiff (n := (1 : ℕ∞))).of_le le_rfl
  have hderiv_eq (ε n : ℝ) (hn : n ≠ 0) : deriv (P1 ε) n = pStar n + ε * κ n :=
    ((hPs.differentiableAt hn).hasDerivAt.add ((hK_deriv n).const_mul ε)).deriv
  have hP1_Ps (ε : ℝ) : IsPriceSchedule (P1 ε) := isPriceSchedule_iff.mpr
    ⟨hPs.continuous.add (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun x ↦ (hK_deriv x).continuousAt)),
     by simp [P1, K_int, hPs.map_zero], hPs.contDiffOn.add (contDiff_const.mul hK_cd).contDiffOn⟩
  have h_pert_side : ∃ ε' > (0 : ℝ), ∀ ε ∈ Icc (-ε') ε', StrictMonoOn (deriv (P1 ε)) ({0}ᶜ) := by
    rcases hside with hb0 | ha0
    · obtain ⟨ε', hε', hε_sm⟩ := strictMonoOn_add_smul_of_compact_subset isOpen_Iio
        ordConnected_Iio (hp_cd.mono fun _ h ↦ h.ne) (hp_mono.mono fun _ h ↦ h.ne)
        ((κ.contDiff (n := (1 : ℕ∞))).contDiffOn) isCompact_Icc
        (fun x hx ↦ ⟨hx.2.trans_lt hb0, hpos_d x hx⟩)
        fun x hx ↦ hκ_zero x fun hmem ↦ hx.2 (Ioo_subset_Icc_self hmem)
      refine ⟨ε', hε', fun ε hε x hx y hy hxy ↦ ?_⟩
      rw [hderiv_eq ε x hx, hderiv_eq ε y hy]
      rcases lt_or_gt_of_ne hx with hx0 | hx0 <;> rcases lt_or_gt_of_ne hy with hy0 | hy0
      · exact hε_sm ε hε hx0 hy0 hxy
      · let u := b / 2; have hu0 : u < 0 := by dsimp [u]; linarith
        have hu_out : u ∉ Ioo a b := fun h ↦ by dsimp [u] at h; linarith [h.2]
        rw [hκ_zero y fun h ↦ by linarith [h.2, hb0], mul_zero, add_zero]
        rcases lt_or_ge x u with hxu | hux
        · have h1 := hε_sm ε hε hx0 hu0 hxu
          dsimp only at h1; rw [hκ_zero u hu_out, mul_zero, add_zero] at h1
          exact h1.trans (hp_mono hu0.ne hy0.ne' (hu0.trans hy0))
        · simp only [hκ_zero x fun h ↦ by dsimp [u] at hux; linarith [h.2], mul_zero, add_zero]
          exact hp_mono hx hy hxy
      · linarith
      · simp only [hκ_zero x fun h ↦ by linarith [h.2, hb0],
          hκ_zero y fun h ↦ by linarith [h.2, hb0], mul_zero, add_zero]
        exact hp_mono hx hy hxy
    · obtain ⟨ε', hε', hε_sm⟩ := strictMonoOn_add_smul_of_compact_subset isOpen_Ioi
        ordConnected_Ioi (hp_cd.mono fun _ h ↦ h.ne') (hp_mono.mono fun _ h ↦ h.ne')
        ((κ.contDiff (n := (1 : ℕ∞))).contDiffOn) isCompact_Icc
        (fun x hx ↦ ⟨ha0.trans_le hx.1, hpos_d x hx⟩)
        fun x hx ↦ hκ_zero x fun hmem ↦ hx.2 (Ioo_subset_Icc_self hmem)
      refine ⟨ε', hε', fun ε hε x hx y hy hxy ↦ ?_⟩
      rw [hderiv_eq ε x hx, hderiv_eq ε y hy]
      rcases lt_or_gt_of_ne hx with hx0 | hx0 <;> rcases lt_or_gt_of_ne hy with hy0 | hy0
      · simp only [hκ_zero x fun h ↦ by linarith [h.1, ha0],
          hκ_zero y fun h ↦ by linarith [h.1, ha0], mul_zero, add_zero]
        exact hp_mono hx hy hxy
      · let u := a / 2; have hu0 : 0 < u := by dsimp [u]; linarith
        have hu_out : u ∉ Ioo a b := fun h ↦ by dsimp [u] at h; linarith [h.1]
        rw [hκ_zero x fun h ↦ by linarith [h.1, ha0], mul_zero, add_zero]
        rcases lt_or_ge u y with huy | hyu
        · have h1 := hε_sm ε hε hu0 hy0 huy
          dsimp only at h1; rw [hκ_zero u hu_out, mul_zero, add_zero] at h1
          exact (hp_mono hx0.ne hu0.ne' (hx0.trans hu0)).trans h1
        · simp only [hκ_zero y fun h ↦ by dsimp [u] at hyu; linarith [h.1], mul_zero, add_zero]
          exact hp_mono hx hy hxy
      · linarith
      · exact hε_sm ε hε hx0 hy0 hxy
  obtain ⟨ε', hε', hsm_deriv⟩ := h_pert_side
  refine ⟨hκ_zero, hderiv_eq, ε', hε', fun ε hε ↦ ?_⟩
  have hAdm_ε : IsAdmissible K γc (P1 ε) := (isAdmissible_two_le_iff hK hγc).mpr
    ⟨hP1_Ps ε, strictConvexOn_of_isPriceSchedule_strictMonoOn_deriv (hP1_Ps ε) (hsm_deriv ε hε)⟩
  have hL_eq : leftSlopeLim (P1 ε) = leftSlopeLim Pstar :=
    tendsto_nhds_unique (tendsto_deriv_atBot_leftSlopeLim hK hγc hAdm_ε)
      ((tendsto_deriv_atBot_leftSlopeLim hK hγc hAdm).congr' <| by
        filter_upwards [eventually_lt_atBot (min a 0)] with x hx
        rw [hderiv_eq ε x (hx.trans_le (min_le_right _ _)).ne,
          hκ_zero x fun h ↦ by linarith [h.1, hx.trans_le (min_le_left _ _)], mul_zero, add_zero])
  have hR_eq : rightSlopeLim (P1 ε) = rightSlopeLim Pstar :=
    tendsto_nhds_unique (tendsto_deriv_atTop_rightSlopeLim hK hγc hAdm_ε)
      ((tendsto_deriv_atTop_rightSlopeLim hK hγc hAdm).congr' <| by
        filter_upwards [eventually_gt_atTop (max b 0)] with x hx
        rw [hderiv_eq ε x ((le_max_right b 0).trans_lt hx).ne',
          hκ_zero x fun h ↦ by linarith [h.2, (le_max_left b 0).trans_lt hx], mul_zero, add_zero])
  exact ⟨hAdm_ε, hL_eq, hR_eq⟩

private lemma marginalInv_hasDerivAt_of_Icc {K : ℕ} {γc : ℝ} {Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hAdm : IsAdmissible K γc Pstar)
    {a₁ a b b₁ : ℝ} (ha₁ : a₁ < a) (hab : a < b) (hb₁ : b < b₁)
    (hside : b₁ < 0 ∨ 0 < a₁) (hpos_d : ∀ x ∈ Icc a₁ b₁, 0 < deriv (deriv Pstar) x) :
    let pStar := deriv Pstar
    let ψ : ℝ → ℝ := fun m ↦ (marginalInv Pstar (m : EReal)).toReal
    0 < min (pStar a - pStar a₁) (pStar b₁ - pStar b) ∧
      (∀ m ∈ Ioo (pStar a₁) (pStar b₁),
        ψ m ∈ Ioo a₁ b₁ ∧ pStar (ψ m) = m ∧ HasDerivAt ψ (deriv pStar (ψ m))⁻¹ m) ∧
      ContinuousOn ψ (Ioo (pStar a₁) (pStar b₁)) ∧
      ∃ c_min > (0 : ℝ), ∀ x ∈ Icc a₁ b₁, c_min ≤ deriv pStar x := by
  let pStar := deriv Pstar; let ψ : ℝ → ℝ := fun m ↦ (marginalInv Pstar (m : EReal)).toReal
  have hPs := hAdm.isPriceSchedule; have hp_mono := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm
  have hp_cd := hPs.contDiffOn_deriv
  have hnz_Icc : ∀ x ∈ Icc a₁ b₁, x ≠ 0 := fun x hx ↦ by
    rcases hside with h | h <;> [exact (hx.2.trans_lt h).ne; exact (h.trans_le hx.1).ne']
  have hη : 0 < min (pStar a - pStar a₁) (pStar b₁ - pStar b) := lt_min
    (sub_pos.mpr (hp_mono (hnz_Icc _ ⟨le_rfl, (ha₁.trans hab).le.trans hb₁.le⟩)
      (hnz_Icc _ ⟨ha₁.le, (hab.trans hb₁).le⟩) ha₁))
    (sub_pos.mpr (hp_mono (hnz_Icc _ ⟨(ha₁.trans hab).le, hb₁.le⟩)
      (hnz_Icc _ ⟨(ha₁.trans hab).le.trans hb₁.le, le_rfl⟩) hb₁))
  have hp_cont : ContinuousOn pStar (Icc a₁ b₁) := hPs.continuousOn_deriv.mono hnz_Icc
  have hψ_cont : ContinuousOn ψ (Ioo (pStar a₁) (pStar b₁)) :=
    (continuousOn_toReal_marginalInv hK hγc hAdm).mono fun m hm ↦
      ⟨(leftSlopeLim_lt_deriv hK hγc hAdm
        (hnz_Icc a₁ ⟨le_rfl, (ha₁.trans hab).le.trans hb₁.le⟩)).trans
          (EReal.coe_lt_coe_iff.mpr hm.1),
      (EReal.coe_lt_coe_iff.mpr hm.2).trans (deriv_lt_rightSlopeLim hK hγc hAdm
        (hnz_Icc b₁ ⟨(ha₁.trans hab).le.trans hb₁.le, le_rfl⟩))⟩
  have hψ_mem : ∀ m ∈ Ioo (pStar a₁) (pStar b₁), ψ m ∈ Ioo a₁ b₁ ∧ pStar (ψ m) = m := fun m hm ↦ by
    obtain ⟨x, hx_Icc, hpx⟩ := intermediate_value_Icc (ha₁.trans (hab.trans hb₁)).le hp_cont
      ⟨hm.1.le, hm.2.le⟩
    have hψ_eq : ψ m = x := by
      dsimp [ψ]; rw [← hpx, marginalInv_deriv hK hγc hAdm (hnz_Icc x hx_Icc), EReal.toReal_coe]
    exact ⟨hψ_eq ▸ ⟨lt_of_le_of_ne hx_Icc.1 fun he ↦ hm.1.ne (by rw [← hpx, he]),
      lt_of_le_of_ne hx_Icc.2 fun he ↦ hm.2.ne' (by rw [← hpx, he])⟩, hψ_eq ▸ hpx⟩
  have hψ_deriv : ∀ m ∈ Ioo (pStar a₁) (pStar b₁),
      ψ m ∈ Ioo a₁ b₁ ∧ pStar (ψ m) = m ∧ HasDerivAt ψ (deriv pStar (ψ m))⁻¹ m := fun m hm ↦ by
    obtain ⟨hmem, hpeq⟩ := hψ_mem m hm
    refine ⟨hmem, hpeq, HasDerivAt.of_local_left_inverse
      (hψ_cont.continuousAt (isOpen_Ioo.mem_nhds hm))
      ((hp_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds (hnz_Icc _ (Ioo_subset_Icc_self hmem)))).hasDerivAt
      (hpos_d _ (Ioo_subset_Icc_self hmem)).ne'
      (eventually_of_mem (isOpen_Ioo.mem_nhds hm) fun y hy ↦ (hψ_mem y hy).2)⟩
  have hcd_deriv : ContinuousOn (deriv pStar) (Icc a₁ b₁) :=
    ((hp_cd.continuousOn_derivWithin isOpen_compl_singleton.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (derivWithin_of_isOpen isOpen_compl_singleton hx).symm).mono hnz_Icc
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (ha₁.trans (hab.trans hb₁)).le) hcd_deriv
  exact ⟨hη, hψ_deriv, hψ_cont, deriv pStar x_min, hpos_d x_min hx_min_mem, fun _ hx ↦ hx_min hx⟩

private lemma variational_euler_lagrange_eq_zero {K : ℕ} {γc γd : ℝ}
    {f g Pstar A B : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hAdm : IsAdmissible K γc Pstar)
    (hA : ∀ z : ℝ, HasDerivAt A (f z) z) (hB : ∀ z : ℝ, HasDerivAt B (g z * f z) z)
    {n₀ : ℝ} (hn₀_ne : n₀ ≠ 0) (hn₀_dpos : 0 < deriv (deriv Pstar) n₀)
    (hloc : ∀ a b : ℝ, ∀ hab : a < b, (b < 0 ∨ 0 < a) → n₀ ∈ Ioo a b →
      (∀ x ∈ Icc a b, 0 < deriv (deriv Pstar) x) →
      ∃ δ₀ > (0 : ℝ), ∀ ε ∈ Icc (-δ₀) δ₀,
        let κ : ContDiffBump ((a + b) / 2) :=
          ⟨(b - a) / 4, (b - a) / 2, by linarith [hab], by linarith [hab]⟩
        (∫ n in Icc a b, (γd * n - (deriv Pstar n + ε * κ n)) *
            A (oliEffY K γc Pstar n (deriv Pstar n + ε * κ n)) +
          B (oliEffY K γc Pstar n (deriv Pstar n + ε * κ n))) ≤
        (∫ n in Icc a b, (γd * n - deriv Pstar n) *
            A (oliEffY K γc Pstar n (deriv Pstar n)) +
          B (oliEffY K γc Pstar n (deriv Pstar n)))) :
    let pStar := deriv Pstar; let z := pStar n₀ + (K : ℝ) * γc * n₀;
    -A z + (γd * n₀ - pStar n₀ + g z) * f z * (1 + ((K : ℝ) - 1) * γc / deriv pStar n₀) = 0 := by
  let pStar := deriv Pstar
  let E : ℝ → ℝ := fun n ↦ -A (pStar n + (K : ℝ) * γc * n) +
    (γd * n - pStar n + g (pStar n + (K : ℝ) * γc * n)) * f (pStar n + (K : ℝ) * γc * n) *
      (1 + ((K : ℝ) - 1) * γc / deriv pStar n)
  change E n₀ = 0; by_contra hE_ne
  have hPs := hAdm.isPriceSchedule; have hp_cd := hPs.contDiffOn_deriv
  have hg_cont : Continuous g := (assG_iff.mp hG).1.continuous
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun z ↦ (hA z).continuousAt
  have hB_cont : Continuous B := continuous_iff_continuousAt.mpr fun z ↦ (hB z).continuousAt
  have hcd_dp : ContinuousOn (deriv pStar) ({0}ᶜ) :=
    (hp_cd.continuousOn_derivWithin isOpen_compl_singleton.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (derivWithin_of_isOpen isOpen_compl_singleton hx).symm
  have hca_p : ContinuousAt pStar n₀ :=
    hPs.continuousOn_deriv.continuousAt (isOpen_compl_singleton.mem_nhds hn₀_ne)
  have hca_dp : ContinuousAt (deriv pStar) n₀ :=
    hcd_dp.continuousAt (isOpen_compl_singleton.mem_nhds hn₀_ne)
  have hca_E : ContinuousAt E n₀ := by
    have hca_z : ContinuousAt (fun n ↦ pStar n + (K : ℝ) * γc * n) n₀ :=
      hca_p.add (continuousAt_const.mul continuousAt_id)
    exact (hA_cont.continuousAt.comp hca_z).neg.add
      (((((continuousAt_const.mul continuousAt_id).sub hca_p).add
        (hg_cont.continuousAt.comp hca_z)).mul (hf_cont.continuousAt.comp hca_z)).mul
        (continuousAt_const.add (continuousAt_const.div hca_dp hn₀_dpos.ne')))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp
    ((hca_dp.eventually (Ioi_mem_nhds hn₀_dpos)).and (isOpen_compl_singleton.mem_nhds hn₀_ne))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hca_E (|E n₀| / 2)
    (half_pos (abs_pos.mpr hE_ne))
  let r : ℝ := min δ₁ δ₂ / 4; have hr : 0 < r := by positivity
  let a₁ := n₀ - 2 * r; let a := n₀ - r; let b := n₀ + r; let b₁ := n₀ + 2 * r
  have ha₁ : a₁ < a := by dsimp [a₁, a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb₁ : b < b₁ := by dsimp [b, b₁]; linarith
  have hIcc_ball₁ : Icc a₁ b₁ ⊆ Metric.ball n₀ δ₁ := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : r ≤ δ₁ / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp [a₁, b₁] at hx; exact ⟨by linarith [hx.1, hδ₁], by linarith [hx.2, hδ₁]⟩
  have hIcc_nz : ∀ x ∈ Icc a₁ b₁, x ≠ 0 := fun x hx ↦ (hball₁ (hIcc_ball₁ hx)).2
  have hside₁ : b₁ < 0 ∨ 0 < a₁ := by
    by_contra hnot; push Not at hnot; exact hIcc_nz 0 ⟨hnot.2, hnot.1⟩ rfl
  have hside : b < 0 ∨ 0 < a := hside₁.imp (fun h ↦ hb₁.trans h) (fun h ↦ h.trans ha₁)
  have hIcc_dp : ∀ x ∈ Icc a₁ b₁, 0 < deriv pStar x := fun x hx ↦ (hball₁ (hIcc_ball₁ hx)).1
  have hIcc_ab_dp : ∀ x ∈ Icc a b, 0 < deriv pStar x :=
    fun x hx ↦ hIcc_dp x ⟨ha₁.le.trans hx.1, hx.2.trans hb₁.le⟩
  have hn₀_Ioo : n₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  obtain ⟨δ₀, hδ₀, hloc_le⟩ := hloc a b hab hside hn₀_Ioo hIcc_ab_dp
  let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  obtain ⟨hη, hψ_deriv, hψ_cont, c_min, hc_min, hc_min_le⟩ :=
    marginalInv_hasDerivAt_of_Icc hK hγc hAdm ha₁ hab hb₁ hside₁ hIcc_dp
  let η₀ := min (pStar a - pStar a₁) (pStar b₁ - pStar b)
  let ψ : ℝ → ℝ := fun m ↦ (marginalInv Pstar (m : EReal)).toReal
  let y_fn : ℝ → ℝ → ℝ := fun ε n ↦ oliEffY K γc Pstar n (pStar n + ε * κ n)
  let F : ℝ → ℝ → ℝ := fun ε n ↦
    (γd * n - (pStar n + ε * κ n)) * A (y_fn ε n) + B (y_fn ε n)
  let F' : ℝ → ℝ → ℝ := fun ε n ↦ (-A (y_fn ε n) +
    (γd * n - (pStar n + ε * κ n) + g (y_fn ε n)) * f (y_fn ε n) *
      (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)))) * κ n
  have hnz_ab : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx ↦ hIcc_nz x ⟨ha₁.le.trans hx.1, hx.2.trans hb₁.le⟩
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ K))
  have hm_mem : ∀ ε ∈ Ioo (-η₀) η₀, ∀ n ∈ Icc a b,
      pStar n + ε * κ n ∈ Ioo (pStar a₁) (pStar b₁) := fun ε hε n hn ↦ by
    have hp_ab := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm
    have hna := hp_ab.monotoneOn (hnz_ab a ⟨le_rfl, hab.le⟩) (hnz_ab n hn) hn.1
    have hnb := hp_ab.monotoneOn (hnz_ab n hn) (hnz_ab b ⟨hab.le, le_rfl⟩) hn.2
    have hεk : |ε * κ n| < η₀ := by
      rw [abs_mul, abs_of_nonneg κ.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) κ.le_one).trans_lt (abs_lt.mpr hε)
    exact ⟨by linarith [(abs_lt.mp hεk).1, min_le_left (pStar a - pStar a₁) (pStar b₁ - pStar b)],
      by linarith [(abs_lt.mp hεk).2, min_le_right (pStar a - pStar a₁) (pStar b₁ - pStar b)]⟩
  have hF_diff : ∀ n ∈ Icc a b, ∀ ε ∈ Ioo (-η₀) η₀, HasDerivAt (F · n) (F' ε n) ε :=
    fun n hn ε hε ↦ by
      obtain ⟨_, _, hψ_d⟩ := hψ_deriv _ (hm_mem ε hε n hn)
      have hm_d : HasDerivAt (fun t ↦ pStar n + t * κ n) (κ n) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (κ n)).const_add (pStar n)
      have hy_d : HasDerivAt (fun t ↦ y_fn t n)
          (κ n * (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)))) ε := by
        refine (((hm_d.add_const (γc * n)).add
          ((hψ_d.comp ε hm_d).const_mul (γc * ((K : ℝ) - 1)))).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by dsimp [y_fn, oliEffY, ψ])).congr_deriv
          (by simp only [div_eq_mul_inv]; ring)
      exact ((((hasDerivAt_const ε (γd * n)).sub hm_d).mul
        ((hA (y_fn ε n)).comp ε hy_d)).add ((hB (y_fn ε n)).comp ε hy_d)).congr_deriv
        (by dsimp [F']; ring)
  have h_abs_Icc {u v x : ℝ} (hx : x ∈ Icc u v) : |x| ≤ max |u| |v| := abs_le.mpr
    ⟨by linarith [neg_le_abs u, le_max_left |u| |v|, hx.1],
     by linarith [le_abs_self v, le_max_right |u| |v|, hx.2]⟩
  let Mp₁ := max |pStar a₁| |pStar b₁|
  let Ry := Mp₁ + γc * max |a| |b| + γc * ((K : ℝ) - 1) * max |a₁| |b₁|
  have hy_bnd : ∀ ε ∈ Ioo (-η₀) η₀, ∀ n ∈ Icc a b, y_fn ε n ∈ Icc (-Ry) Ry :=
    fun ε hε n hn ↦ by
      have hm_oo := hm_mem ε hε n hn
      have hm_abs := h_abs_Icc (Ioo_subset_Icc_self hm_oo); have hn_abs := h_abs_Icc hn
      have hψ_abs := h_abs_Icc (Ioo_subset_Icc_self (hψ_deriv _ hm_oo).1)
      have hy_abs : |y_fn ε n| ≤ Ry := by
        dsimp only [y_fn, oliEffY, ψ]
        have h1 : |pStar n + ε * κ n + γc * n + γc * ((K : ℝ) - 1) *
            (marginalInv Pstar ↑(pStar n + ε * κ n)).toReal| ≤ |pStar n + ε * κ n| + |γc * n| +
            |γc * ((K : ℝ) - 1) * (marginalInv Pstar ↑(pStar n + ε * κ n)).toReal| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hγc, abs_of_nonneg hK_nn] at h1
        have h2 := mul_le_mul_of_nonneg_left hψ_abs (mul_nonneg hγc.le hK_nn)
        have h3 := mul_le_mul_of_nonneg_left hn_abs hγc.le; dsimp only [Ry, Mp₁]; linarith
      exact abs_le.mp hy_abs
  have hRy_nn : 0 ≤ Ry := by
    have := hy_bnd 0 ⟨neg_lt_zero.mpr hη, hη⟩ a ⟨le_rfl, hab.le⟩; linarith [this.1, this.2]
  obtain ⟨yA, _, hyA_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith))
    ((continuous_abs.comp hA_cont).continuousOn : ContinuousOn (fun t ↦ |A t|) (Icc (-Ry) Ry))
  obtain ⟨yf, _, hyf_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith))
    (hf_cont.continuousOn : ContinuousOn f (Icc (-Ry) Ry))
  obtain ⟨yg, _, hyg_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith))
    ((continuous_abs.comp hg_cont).continuousOn : ContinuousOn (fun t ↦ |g t|) (Icc (-Ry) Ry))
  let Bnd : ℝ := |A yA| +
    (|γd| * max |a| |b| + Mp₁ + |g yg|) * f yf * (1 + γc * ((K : ℝ) - 1) / c_min)
  have hF'_bound : ∀ᵐ n ∂(volume.restrict (Icc a b)), ∀ ε ∈ Ioo (-η₀) η₀, ‖F' ε n‖ ≤ Bnd := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with n hn ε hε
    have hm_oo := hm_mem ε hε n hn; have hy_mem := hy_bnd ε hε n hn
    have hm_abs := h_abs_Icc (Ioo_subset_Icc_self hm_oo); have hn_abs := h_abs_Icc hn
    have hdp_ge := hc_min_le _ (Ioo_subset_Icc_self (hψ_deriv _ hm_oo).1)
    have hpos_t : 0 < 1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)) := by
      have := hc_min.trans_le hdp_ge; positivity
    have hdiv_le : 1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)) ≤
        1 + γc * ((K : ℝ) - 1) / c_min :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg hγc.le hK_nn) hc_min hdp_ge)
    have hlin : |γd * n - (pStar n + ε * κ n) + g (y_fn ε n)| ≤
        |γd| * max |a| |b| + Mp₁ + |g yg| := by
      have hg_le : |g (y_fn ε n)| ≤ |g yg| := hyg_max hy_mem
      have h_sub := (abs_add_le (γd * n - (pStar n + ε * κ n)) _).trans
        (add_le_add (abs_sub (γd * n) _) hg_le)
      rw [abs_mul] at h_sub; have := mul_le_mul_of_nonneg_left hn_abs (abs_nonneg γd)
      dsimp only [Mp₁]; linarith
    have h_prod := mul_le_mul (mul_le_mul hlin (hyf_max hy_mem) (hf_pos _).le (by positivity))
      hdiv_le hpos_t.le (mul_nonneg (by positivity) (hf_pos _).le)
    have h2 : |A (y_fn ε n)| + |γd * n - (pStar n + ε * κ n) + g (y_fn ε n)| * f (y_fn ε n) *
        (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n))) ≤ Bnd := by
      have hA_le : |A (y_fn ε n)| ≤ |A yA| := hyA_max hy_mem
      dsimp [Bnd]; linarith
    have h_term : |(γd * n - (pStar n + ε * κ n) + g (y_fn ε n)) * f (y_fn ε n) *
        (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)))| =
        |γd * n - (pStar n + ε * κ n) + g (y_fn ε n)| * f (y_fn ε n) *
        (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n))) := by
      rw [abs_mul, abs_mul, abs_of_pos (hf_pos _), abs_of_pos hpos_t]
    have h_abs1 : |-A (y_fn ε n) + (γd * n - (pStar n + ε * κ n) + g (y_fn ε n)) * f (y_fn ε n) *
        (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n)))| ≤
        |A (y_fn ε n)| + |γd * n - (pStar n + ε * κ n) + g (y_fn ε n)| * f (y_fn ε n) *
          (1 + γc * ((K : ℝ) - 1) / deriv pStar (ψ (pStar n + ε * κ n))) :=
      (abs_add_le (-A (y_fn ε n)) _).trans (by rw [abs_neg, h_term])
    rw [Real.norm_eq_abs]; dsimp only [F']; rw [abs_mul, abs_of_nonneg κ.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) κ.le_one).trans (h_abs1.trans h2)
  have hm_on (ε : ℝ) : ContinuousOn (fun n ↦ pStar n + ε * κ n) (Icc a b) :=
    (hPs.continuousOn_deriv.mono hnz_ab).add (continuousOn_const.mul κ.continuous.continuousOn)
  have hψ_on {ε : ℝ} (hε : ε ∈ Ioo (-η₀) η₀) :
      ContinuousOn (fun n ↦ ψ (pStar n + ε * κ n)) (Icc a b) :=
    hψ_cont.comp (hm_on ε) fun n hn ↦ hm_mem ε hε n hn
  have hy_on {ε : ℝ} (hε : ε ∈ Ioo (-η₀) η₀) : ContinuousOn (y_fn ε) (Icc a b) :=
    ((hm_on ε).add (continuousOn_const.mul continuousOn_id)).add (continuousOn_const.mul (hψ_on hε))
  have hη_mem : (0 : ℝ) ∈ Ioo (-η₀) η₀ := ⟨neg_lt_zero.mpr hη, hη⟩
  have hcont_F_on {ε : ℝ} (hε : ε ∈ Ioo (-η₀) η₀) : ContinuousOn (F ε) (Icc a b) :=
    ((((continuousOn_const (c := γd)).mul continuousOn_id).sub (hm_on ε)).mul
      (hA_cont.continuousOn.comp (hy_on hε) fun _ _ ↦ mem_univ _)).add
      (hB_cont.continuousOn.comp (hy_on hε) fun _ _ ↦ mem_univ _)
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (Icc a b)) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hη_mem) fun _ hε ↦
      (hcont_F_on hε).aestronglyMeasurable measurableSet_Icc
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Icc a b)) := by
    have hcont_dp : ContinuousOn (fun n ↦ deriv pStar (ψ (pStar n + 0 * κ n))) (Icc a b) :=
      hcd_dp.comp (hψ_on hη_mem) fun n hn ↦
        hIcc_nz _ (Ioo_subset_Icc_self (hψ_deriv _ (hm_mem 0 hη_mem n hn)).1)
    have hcont_F'0 : ContinuousOn (F' 0) (Icc a b) := by
      dsimp only [F']
      refine ((hA_cont.continuousOn.comp (hy_on hη_mem) fun _ _ ↦ mem_univ _).neg.add
        ((((((continuousOn_const (c := γd)).mul continuousOn_id).sub (hm_on 0)).add
          (hg_cont.continuousOn.comp (hy_on hη_mem) fun _ _ ↦ mem_univ _)).mul
          (hf_cont.continuousOn.comp (hy_on hη_mem) fun _ _ ↦ mem_univ _)).mul
          (continuousOn_const.add (continuousOn_const.div hcont_dp fun n hn ↦
            (hIcc_dp _ (Ioo_subset_Icc_self
              (hψ_deriv _ (hm_mem 0 hη_mem n hn)).1)).ne')))).mul
        κ.continuous.continuousOn
    exact hcont_F'0.aestronglyMeasurable measurableSet_Icc
  have hderiv_I := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (isOpen_Ioo.mem_nhds hη_mem) hF_meas (hcont_F_on hη_mem).integrableOn_Icc hF'0_meas hF'_bound
    (integrableOn_const (C := Bnd) (hs := measure_Icc_lt_top.ne))
    (ae_restrict_of_forall_mem measurableSet_Icc fun n hn ε hε ↦ hF_diff n hn ε hε)
  have hF'0_eq : ∀ n ∈ Icc a b, F' 0 n = E n * κ n := fun n hn ↦ by
    have hψ_n : ψ (pStar n) = n := by
      dsimp [ψ]; rw [marginalInv_deriv hK hγc hAdm (hnz_ab n hn), EReal.toReal_coe]
    have hψ_n' : (marginalInv Pstar (pStar n : EReal)).toReal = n := hψ_n
    have hy_n : y_fn 0 n = pStar n + (K : ℝ) * γc * n := by
      dsimp only [y_fn, oliEffY]; rw [zero_mul, add_zero, hψ_n']; ring
    dsimp [F', E]; rw [zero_mul, add_zero, hψ_n, hy_n]; ring
  have hint_Ioo : ∫ n in Ioo a b, E n * κ n = 0 := by
    have hlocal_max : IsLocalMax (fun ε ↦ ∫ n in Icc a b, F ε n) 0 :=
      eventually_of_mem (Icc_mem_nhds (neg_lt_zero.mpr hδ₀) hδ₀) fun ε hε ↦ by
        simpa [F, y_fn, pStar] using hloc_le ε hε
    have hz := hlocal_max.hasDerivAt_eq_zero hderiv_I.2
    rw [setIntegral_congr_fun measurableSet_Icc hF'0_eq] at hz
    rwa [← integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioc]
  have hE_ball : ∀ x ∈ Icc a b, |E x - E n₀| < |E n₀| / 2 := fun x hx ↦ hball₂ <| by
    rw [Real.dist_eq, abs_lt]
    have : r ≤ δ₂ / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp [a, b] at hx; exact ⟨by linarith [hx.1, hδ₂], by linarith [hx.2, hδ₂]⟩
  have hca_z_on : ContinuousOn (fun n ↦ pStar n + (K : ℝ) * γc * n) (Icc a b) :=
    (hPs.continuousOn_deriv.mono hnz_ab).add (continuousOn_const.mul continuousOn_id)
  have hcont_E_on : ContinuousOn E (Icc a b) := by
    dsimp only [E]
    exact (hA_cont.continuousOn.comp hca_z_on fun _ _ ↦ mem_univ _).neg.add
      ((((((continuousOn_const (c := γd)).mul continuousOn_id).sub
        (hPs.continuousOn_deriv.mono hnz_ab)).add
        (hg_cont.continuousOn.comp hca_z_on fun _ _ ↦ mem_univ _)).mul
        (hf_cont.continuousOn.comp hca_z_on fun _ _ ↦ mem_univ _)).mul
        (continuousOn_const.add (continuousOn_const.div (hcd_dp.mono hnz_ab)
          fun x hx ↦ (hIcc_ab_dp x hx).ne')))
  have hint_ab_E : IntegrableOn (fun x ↦ E x * κ x) (Ioo a b) :=
    (hcont_E_on.mul κ.continuous.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hκ1 : κ n₀ = 1 := κ.one_of_mem_closedBall <| by
    have hmid : n₀ = (a + b) / 2 := by dsimp [a, b]; ring
    rw [Metric.mem_closedBall, hmid, dist_self]; exact κ.rIn_pos.le
  have hcontra {c : ℝ} (hpos : ∀ x ∈ Ioo a b, 0 < c * E x) : False := by
    have hz := eq_zero_on_open_of_nonneg_integral_zero (φ := fun x ↦ c * (E x * κ x)) isOpen_Ioo
      ((continuousOn_const.mul (hcont_E_on.mul κ.continuous.continuousOn)).mono
        Ioo_subset_Icc_self)
      (fun x hx ↦ by rw [← mul_assoc]; exact mul_nonneg (hpos x hx).le κ.nonneg)
      (hint_ab_E.const_mul c)
      (by rw [MeasureTheory.integral_const_mul, hint_Ioo, mul_zero]) n₀ hn₀_Ioo
    rw [hκ1, mul_one] at hz; exact (hpos n₀ hn₀_Ioo).ne' hz
  rcases lt_or_gt_of_ne hE_ne with hE_neg | hE_pos
  · refine hcontra (c := -1) fun x hx ↦ ?_
    have := abs_lt.mp (hE_ball x (Ioo_subset_Icc_self hx)); rw [abs_of_neg hE_neg] at this; linarith
  · refine hcontra (c := 1) fun x hx ↦ ?_
    have := abs_lt.mp (hE_ball x (Ioo_subset_Icc_self hx)); rw [abs_of_pos hE_pos] at this; linarith

end VariationalPerturbation

section OligopolyODEProof

private lemma perturbation_Icc_le {K : ℕ} {γc γd : ℝ} {f g Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hNE : IsSymmetricNashEquilibrium K γc γd f g Pstar)
    {a b : ℝ} (hab : a < b) (hside : b < 0 ∨ 0 < a)
    (hpos_d : ∀ x ∈ Icc a b, 0 < deriv (deriv Pstar) x) :
    ∃ δ₀ > (0 : ℝ), ∀ ε ∈ Icc (-δ₀) δ₀,
      let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
      (b < 0 → ∫ n in Icc a b, oliEtaMinus K γc γd f g Pstar n (deriv Pstar n + ε * κ n) ≤
        ∫ n in Icc a b, oliEtaMinus K γc γd f g Pstar n (deriv Pstar n)) ∧
      (0 < a → ∫ n in Icc a b, oliEtaPlus K γc γd f g Pstar n (deriv Pstar n + ε * κ n) ≤
        ∫ n in Icc a b, oliEtaPlus K γc γd f g Pstar n (deriv Pstar n)) := by
  let κ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  let P1 : ℝ → ℝ → ℝ := fun ε n ↦ Pstar n + ε * ∫ t in (0 : ℝ)..n, κ t
  obtain ⟨hAdm, hMax⟩ := isSymmetricNashEquilibrium_iff.mp hNE
  obtain ⟨hκ_zero, hderiv_eq, ε', hε', hpert⟩ :=
    perturbation_admissible_and_limits hK hγc hAdm hab hside hpos_d
  obtain ⟨_, hint_neg_0, hint_pos_0, hpayoff_0⟩ := dealerPayoffOli_eq_fubini_aux (γd := γd)
    hK hγc hG hf_pos hf_cont hf_int hf2_int hAdm hAdm rfl rfl
  refine ⟨ε', hε', fun ε hε ↦ ?_⟩
  obtain ⟨hAdm_ε, hL_ε, hR_ε⟩ := hpert ε hε
  obtain ⟨hcomp_ε, hint_neg_ε, hint_pos_ε, hpayoff_ε⟩ := dealerPayoffOli_eq_fubini_aux (γd := γd)
    hK hγc hG hf_pos hf_cont hf_int hf2_int hAdm hAdm_ε hL_ε hR_ε
  have hle := hMax (P1 ε) hcomp_ε
  rw [hpayoff_ε, hpayoff_0, EReal.coe_le_coe_iff] at hle
  refine ⟨fun hb0 ↦ ?_, fun ha0 ↦ ?_⟩
  · have hIoi : ∫ n in Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv (P1 ε) n) =
        ∫ n in Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv Pstar n) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [hderiv_eq ε x hx.ne', hκ_zero x fun h ↦ (h.2.trans hb0).not_gt hx, mul_zero, add_zero]
    have hIio : ∫ n in Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv (P1 ε) n) ≤
        ∫ n in Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv Pstar n) := by linarith
    have hsub : Icc a b ⊆ Iio 0 := fun x hx ↦ hx.2.trans_lt hb0
    have hm_diff := (measurableSet_Iio (a := (0 : ℝ))).diff (measurableSet_Icc (a := a) (b := b))
    rw [← Set.union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_self_right hm_diff
        (hint_neg_ε.mono_set hsub) (hint_neg_ε.mono_set sdiff_subset),
      setIntegral_union disjoint_sdiff_self_right hm_diff
        (hint_neg_0.mono_set hsub) (hint_neg_0.mono_set sdiff_subset),
      setIntegral_congr_fun hm_diff fun x hx ↦ by
        rw [hderiv_eq ε x (mem_Iio.mp hx.1).ne, hκ_zero x fun h ↦ hx.2 (Ioo_subset_Icc_self h),
          mul_zero, add_zero],
      setIntegral_congr_fun measurableSet_Icc
        fun x hx ↦ by rw [hderiv_eq ε x (hx.2.trans_lt hb0).ne]] at hIio
    linarith
  · have hIio : ∫ n in Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv (P1 ε) n) =
        ∫ n in Iio 0, oliEtaMinus K γc γd f g Pstar n (deriv Pstar n) :=
      setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
        rw [hderiv_eq ε x (mem_Iio.mp hx).ne,
          hκ_zero x fun h ↦ (mem_Iio.mp hx).not_gt (ha0.trans h.1), mul_zero, add_zero]
    have hIoi : ∫ n in Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv (P1 ε) n) ≤
        ∫ n in Ioi 0, oliEtaPlus K γc γd f g Pstar n (deriv Pstar n) := by linarith
    have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ ha0.trans_le hx.1
    have hm_diff := (measurableSet_Ioi (a := (0 : ℝ))).diff (measurableSet_Icc (a := a) (b := b))
    rw [← Set.union_sdiff_cancel hsub, setIntegral_union disjoint_sdiff_self_right hm_diff
        (hint_pos_ε.mono_set hsub) (hint_pos_ε.mono_set sdiff_subset),
      setIntegral_union disjoint_sdiff_self_right hm_diff
        (hint_pos_0.mono_set hsub) (hint_pos_0.mono_set sdiff_subset),
      setIntegral_congr_fun hm_diff fun x hx ↦ by
        rw [hderiv_eq ε x (mem_Ioi.mp hx.1).ne', hκ_zero x fun h ↦ hx.2 (Ioo_subset_Icc_self h),
          mul_zero, add_zero],
      setIntegral_congr_fun measurableSet_Icc
        fun x hx ↦ by rw [hderiv_eq ε x (ha0.trans_le hx.1).ne']] at hIoi
    linarith

private lemma eqOn_of_nowhereDense_zero {s : Set ℝ} (hs_open : IsOpen s) (hs_ord : s.OrdConnected)
    {p φ₁ φ₂ : ℝ → ℝ} (hp : ContDiffOn ℝ 1 p s) (hsm : StrictMonoOn p s)
    (hφ₁ : ContinuousOn φ₁ s) (hφ₂ : ContinuousOn φ₂ s)
    (heq : ∀ x ∈ s, 0 < deriv p x → φ₁ x = φ₂ x) : ∀ x ∈ s, φ₁ x = φ₂ x := by
  obtain ⟨hnn, hnd⟩ := (strictMonoOn_iff_nonneg_isNowhereDense_deriv_zero hs_open hs_ord hp).mp hsm
  let U : Set ℝ := {y ∈ s | 0 < deriv p y}; have hU_sub : U ⊆ s := fun _ h ↦ h.1
  intro x hx
  have hx_cl : x ∈ closure U := by
    rw [Metric.mem_closure_iff]; intro ε hε; by_contra! hnot
    have hsub : s ∩ Metric.ball x ε ⊆ closure {y ∈ s | deriv p y = 0} := fun y hy ↦
      subset_closure ⟨hy.1, le_antisymm (not_lt.mp fun hpos ↦
        (hnot y ⟨hy.1, hpos⟩).not_gt (dist_comm y x ▸ hy.2)) (hnn y hy.1)⟩
    have h1 : x ∈ interior (s ∩ Metric.ball x ε) := by
      rw [(hs_open.inter Metric.isOpen_ball).interior_eq]; exact ⟨hx, Metric.mem_ball_self hε⟩
    have hmem : x ∈ interior (closure {y ∈ s | deriv p y = 0}) := interior_mono hsub h1
    rw [hnd] at hmem; exact hmem
  have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  exact tendsto_nhds_unique ((hφ₁ x hx).mono_left (nhdsWithin_mono x hU_sub))
    (((hφ₂ x hx).mono_left (nhdsWithin_mono x hU_sub)).congr'
      ((eventually_mem_nhdsWithin (s := U)).mono fun y hy ↦ (heq y hy.1 hy.2).symm))

private lemma lem_oli_unique_of_density {K : ℕ} {γc γd : ℝ} {f g Pstar : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hG : AssG g) (hf_pos : ∀ y, 0 < f y) (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf2_int : Integrable (fun y ↦ y ^ 2 * f y) volume)
    (hNE : IsSymmetricNashEquilibrium K γc γd f g Pstar) :
    IsOligopolyODESol K γc γd f g (deriv Pstar) := by
  obtain ⟨hAdm, _⟩ := isSymmetricNashEquilibrium_iff.mp hNE
  have hPs := hAdm.isPriceSchedule; have hp_cd := hPs.contDiffOn_deriv
  have hp_sm := deriv_strictMonoOn_of_isAdmissible hK hγc hAdm
  obtain ⟨hposF, hposFb, hderivF, hderivFb, hderivH, hderivHb⟩ :=
    eff_pos_and_deriv hG hf_pos hf_cont hf_int hf2_int
  have hF_cont : Continuous (effCDF f) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hderivF z).continuousAt
  have hFb_cont : Continuous (effSurvival f) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hderivFb z).continuousAt
  have hg_cont : Continuous g := (assG_iff.mp hG).1.continuous
  have hdp_cont : ContinuousOn (deriv (deriv Pstar)) ({0}ᶜ) :=
    (hp_cd.continuousOn_derivWithin isOpen_compl_singleton.uniqueDiffOn le_rfl).congr
      fun x hx ↦ (derivWithin_of_isOpen isOpen_compl_singleton hx).symm
  have hz_cont {s : Set ℝ} (hs : s ⊆ ({0}ᶜ : Set ℝ)) :
      ContinuousOn (fun n ↦ deriv Pstar n + (K : ℝ) * γc * n) s :=
    (hPs.continuousOn_deriv.mono hs).add (continuousOn_const.mul continuousOn_id)
  have hA_cont {s : Set ℝ} (hs : s ⊆ ({0}ᶜ : Set ℝ)) :
      ContinuousOn (fun n ↦ odeNumA K γc γd g n (deriv Pstar n)) s := by
    simp only [odeNumA_def]
    exact ((continuousOn_const.mul continuousOn_id).sub (hPs.continuousOn_deriv.mono hs)).add
      (hg_cont.continuousOn.comp (hz_cont hs) fun _ _ ↦ mem_univ _)
  have hK_ne : ((K : ℝ) - 1) * γc ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (by omega : K ≠ 1))) hγc.ne'
  have hsub_neg : Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ h ↦ h.ne
  have hsub_pos : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ h ↦ h.ne'
  have hDm_cont : ContinuousOn (fun n ↦ odeDenMinus K γc γd f g n (deriv Pstar n)) (Iio 0) := by
    simp only [odeDenMinus_def]
    exact ((hF_cont.continuousOn.comp (hz_cont hsub_neg) fun _ _ ↦ mem_univ _).div
      (hf_cont.continuousOn.comp (hz_cont hsub_neg) fun _ _ ↦ mem_univ _)
      fun n _ ↦ (hf_pos _).ne').sub (hA_cont hsub_neg)
  have hDp_cont : ContinuousOn (fun n ↦ odeDenPlus K γc γd f g n (deriv Pstar n)) (Ioi 0) := by
    simp only [odeDenPlus_def]
    exact (((hFb_cont.continuousOn.comp (hz_cont hsub_pos) fun _ _ ↦ mem_univ _).div
      (hf_cont.continuousOn.comp (hz_cont hsub_pos) fun _ _ ↦ mem_univ _)
      fun n _ ↦ (hf_pos _).ne').neg).sub (hA_cont hsub_pos)
  have hmul_neg : ∀ n ∈ Iio (0 : ℝ),
      deriv (deriv Pstar) n * odeDenMinus K γc γd f g n (deriv Pstar n) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (deriv Pstar n) := by
    refine eqOn_of_nowhereDense_zero isOpen_Iio ordConnected_Iio (hp_cd.mono hsub_neg)
      (hp_sm.mono hsub_neg) ((hdp_cont.mono hsub_neg).mul hDm_cont)
      (continuousOn_const.mul (hA_cont hsub_neg)) fun n hn hdp ↦ ?_
    have h_el := variational_euler_lagrange_eq_zero (γd := γd) hK hγc hG hf_pos hf_cont hAdm
      hderivF hderivH hn.ne hdp fun a b hab hside hn_ab hpos_d ↦
        let ⟨δ₀, hδ₀, hle⟩ := perturbation_Icc_le (γd := γd) hK hγc hG hf_pos hf_cont
          hf_int hf2_int hNE hab hside hpos_d
        ⟨δ₀, hδ₀, fun ε hε ↦ by
          simpa only [oliEtaMinus_apply, effCDF_def] using
            (hle ε hε).1 (hside.resolve_right fun ha0 ↦ (ha0.trans hn_ab.1).not_gt hn)⟩
    dsimp only at h_el; set z := deriv Pstar n + (K : ℝ) * γc * n
    have h_id : (deriv (deriv Pstar) n * odeDenMinus K γc γd f g n (deriv Pstar n) -
          ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (deriv Pstar n)) *
          f z * deriv (deriv Pstar) n =
        -(deriv (deriv Pstar) n * deriv (deriv Pstar) n) *
          (-effCDF f z + (γd * n - deriv Pstar n + g z) * f z *
            (1 + ((K : ℝ) - 1) * γc / deriv (deriv Pstar) n)) := by
      rw [odeDenMinus_def, odeNumA_def]; dsimp only [z]
      field_simp [(hf_pos _).ne', hdp.ne']; ring
    rw [h_el, mul_zero] at h_id
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp h_id).resolve_right hdp.ne')).resolve_right
      (hf_pos z).ne']
  have hmul_pos : ∀ n ∈ Ioi (0 : ℝ),
      deriv (deriv Pstar) n * odeDenPlus K γc γd f g n (deriv Pstar n) =
        ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (deriv Pstar n) := by
    refine eqOn_of_nowhereDense_zero isOpen_Ioi ordConnected_Ioi (hp_cd.mono hsub_pos)
      (hp_sm.mono hsub_pos) ((hdp_cont.mono hsub_pos).mul hDp_cont)
      (continuousOn_const.mul (hA_cont hsub_pos)) fun n hn hdp ↦ ?_
    have h_el := variational_euler_lagrange_eq_zero (γd := γd) hK hγc hG hf_pos hf_cont hAdm
      (fun z ↦ by simpa using (hderivFb z).neg) (fun z ↦ by simpa using (hderivHb z).neg)
      hn.ne' hdp fun a b hab hside hn_ab hpos_d ↦
        let ⟨δ₀, hδ₀, hle⟩ := perturbation_Icc_le (γd := γd) hK hγc hG hf_pos hf_cont
          hf_int hf2_int hNE hab hside hpos_d
        ⟨δ₀, hδ₀, fun ε hε ↦ by
          have hr (x m : ℝ) : (γd * x - m) * (-effSurvival f (oliEffY K γc Pstar x m)) +
              (-∫ t in Ioi (oliEffY K γc Pstar x m), g t * f t) =
              oliEtaPlus K γc γd f g Pstar x m := by rw [oliEtaPlus_apply]; ring
          simp only [Pi.neg_apply, hr]
          exact (hle ε hε).2 (hside.resolve_left fun hb0 ↦ (hn_ab.2.trans hb0).not_gt hn)⟩
    simp only [Pi.neg_apply, neg_neg] at h_el; set z := deriv Pstar n + (K : ℝ) * γc * n
    have h_id : (deriv (deriv Pstar) n * odeDenPlus K γc γd f g n (deriv Pstar n) -
          ((K : ℝ) - 1) * γc * odeNumA K γc γd g n (deriv Pstar n)) *
          f z * deriv (deriv Pstar) n =
        -(deriv (deriv Pstar) n * deriv (deriv Pstar) n) *
          (effSurvival f z + (γd * n - deriv Pstar n + g z) * f z *
            (1 + ((K : ℝ) - 1) * γc / deriv (deriv Pstar) n)) := by
      rw [odeDenPlus_def, odeNumA_def]; dsimp only [z]
      field_simp [(hf_pos _).ne', hdp.ne']; ring
    rw [h_el, mul_zero] at h_id
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp h_id).resolve_right hdp.ne')).resolve_right
      (hf_pos z).ne']
  refine isOligopolyODESol_iff.mpr ⟨hp_sm, hp_cd, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · have heq := hmul_neg n hn
    have hden_ne : odeDenMinus K γc γd f g n (deriv Pstar n) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at heq; rw [odeDenMinus_def, (mul_eq_zero.mp heq.symm).resolve_left hK_ne,
        sub_zero] at h0; exact (div_pos (hposF _) (hf_pos _)).ne' h0
    exact ⟨hden_ne, eq_div_of_mul_eq hden_ne heq⟩
  · have heq := hmul_pos n hn
    have hden_ne : odeDenPlus K γc γd f g n (deriv Pstar n) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at heq; rw [odeDenPlus_def, (mul_eq_zero.mp heq.symm).resolve_left hK_ne,
        sub_zero, neg_eq_zero] at h0; exact (div_pos (hposFb _) (hf_pos _)).ne' h0
    exact ⟨hden_ne, eq_div_of_mul_eq hden_ne heq⟩

end OligopolyODEProof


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

private lemma isSymNE_to_isSymmetricNashEquilibrium (M : LiqProvision.Oligopoly.Params)
    (hS : M.Standing) (h21 : M.Assumption21) (P : ℝ → ℝ)
    (hNE : LiqProvision.Oligopoly.IsSymNE M P) :
    IsSymmetricNashEquilibrium M.K M.γc M.γd (LiqProvision.Oligopoly.dens M) (LiqProvision.Oligopoly.condMean M) P := by
  obtain ⟨hf_pos, hf_cont, hf_int, hf2_int, hg_cd, hg_lin⟩ :=
    LiqProvLem36Core.dens_props_of_standing M hS h21
  have hG : AssG (LiqProvision.Oligopoly.condMean M) := assG_iff.mpr ⟨hg_cd, hg_lin⟩
  have hK : 2 ≤ M.K := hS.1
  have hγc : 0 < M.γc := hS.2.1
  have hKpos : 0 < M.K := by omega
  have hAdm_iff : ∀ Q : ℝ → ℝ, LiqProvision.Oligopoly.Admissible M Q ↔ IsAdmissible M.K M.γc Q := fun Q => by
    unfold LiqProvision.Oligopoly.Admissible IsAdmissible LiqProvision.Oligopoly.IsPriceSchedule IsPriceSchedule
    refine and_congr Iff.rfl (forall_congr' fun y => existsUnique_congr fun n => ?_)
    unfold LiqProvision.Oligopoly.IsClientMax LiqProvision.Oligopoly.clientObj IsMaxOn IsMaxFilter
      clientPayoffSym clientPayoff
    simp only [Filter.eventually_principal, mem_univ, forall_true_left]
  have hAdmP : IsAdmissible M.K M.γc P := (hAdm_iff P).mp hNE.1
  refine isSymmetricNashEquilibrium_iff.mpr ⟨hAdmP, fun P1 hComp => ?_⟩
  have hCompM : LiqProvision.Oligopoly.Compatible M (LiqProvision.Oligopoly.devProfile M P1 P) := by
    refine ⟨fun k => (hAdm_iff _).mpr ?_, ?_⟩
    · have := (areCompatible_iff.mp hComp).1 k
      unfold LiqProvision.Oligopoly.devProfile; exact this
    · obtain ⟨y, n, hn⟩ := (areCompatible_iff.mp hComp).2
      refine ⟨y, n, fun n' => ?_⟩
      exact hn (mem_univ n')
  have hCompP : AreCompatible M.K M.γc (fun k : Fin M.K => if k.1 = 0 then P else P) := by
    have h1 := areCompatible_const_of_isAdmissible hK hγc hAdmP
    simpa only [ite_self] using h1
  let r := optTradeHet M.K M.γc (LiqProvision.Oligopoly.devProfile M P1 P)
  let r' := optTradeHet M.K M.γc (LiqProvision.Oligopoly.devProfile M P P)
  have hr : LiqProvision.Oligopoly.IsResponse M (LiqProvision.Oligopoly.devProfile M P1 P) r := fun y n' =>
    isMaxOn_optTradeHet hK hγc hComp y (mem_univ n')
  have hr' : LiqProvision.Oligopoly.IsResponse M (LiqProvision.Oligopoly.devProfile M P P) r' := fun y n' =>
    isMaxOn_optTradeHet hK hγc hCompP y (mem_univ n')
  have hle_val := hNE.2 P1 hCompM r r' hr hr' ⟨0, hKpos⟩ rfl
  have hint1 := integrable_dealerPayoffOli_aux (γd := M.γd) hK hγc hG hf_pos hf_cont hf_int hf2_int hComp
  have hint0 := integrable_dealerPayoffOli_aux (γd := M.γd) hK hγc hG hf_pos hf_cont hf_int hf2_int hCompP
  simp only [dealerPayoffOli_def, dif_pos hKpos]
  rw [payoffEReal_of_integrable hint1, payoffEReal_of_integrable hint0]
  have hdev1 : LiqProvision.Oligopoly.devProfile M P1 P = fun k : Fin M.K => if k.1 = 0 then P1 else P := rfl
  have hdev0 : LiqProvision.Oligopoly.devProfile M P P = fun k : Fin M.K => if k.1 = 0 then P else P := rfl
  have hdv1 : LiqProvision.Oligopoly.dealerValue M P1 (fun y => r y ⟨0, hKpos⟩) =
      ((∫ y, (P1 (r y ⟨0, hKpos⟩) - LiqProvision.Oligopoly.condMean M y * r y ⟨0, hKpos⟩ -
        (M.γd / 2) * r y ⟨0, hKpos⟩ ^ 2) * LiqProvision.Oligopoly.dens M y : ℝ) : EReal) := by
    unfold LiqProvision.Oligopoly.dealerValue
    dsimp only [r]; rw [hdev1]
    exact extIntegral_eq_of_integrable hint1
  have hdv0 : LiqProvision.Oligopoly.dealerValue M P (fun y => r' y ⟨0, hKpos⟩) =
      ((∫ y, (P (r' y ⟨0, hKpos⟩) - LiqProvision.Oligopoly.condMean M y * r' y ⟨0, hKpos⟩ -
        (M.γd / 2) * r' y ⟨0, hKpos⟩ ^ 2) * LiqProvision.Oligopoly.dens M y : ℝ) : EReal) := by
    unfold LiqProvision.Oligopoly.dealerValue
    dsimp only [r']; rw [hdev0]
    exact extIntegral_eq_of_integrable hint0
  rw [hdv1, hdv0] at hle_val
  dsimp only [r, r'] at hle_val; rw [hdev1, hdev0] at hle_val
  exact hle_val

theorem lemma_3_6_impl (M : LiqProvision.Oligopoly.Params) (hS : M.Standing) (h21 : M.Assumption21)
    (P : ℝ → ℝ) (hP : LiqProvision.Oligopoly.IsSymNE M P) :
    LiqProvision.Oligopoly.ODEHolds M (deriv P) := by
  obtain ⟨hf_pos, hf_cont, hf_int, hf2_int, hg_cd, hg_lin⟩ :=
    LiqProvLem36Core.dens_props_of_standing M hS h21
  have hG : AssG (LiqProvision.Oligopoly.condMean M) := assG_iff.mpr ⟨hg_cd, hg_lin⟩
  have hNE := isSymNE_to_isSymmetricNashEquilibrium M hS h21 P hP
  have hsol := lem_oli_unique_of_density (γd := M.γd) hS.1 hS.2.1 hG hf_pos hf_cont hf_int hf2_int hNE
  have harg : ∀ n, LiqProvision.Oligopoly.odeArg M (deriv P) n = deriv P n + (M.K : ℝ) * M.γc * n :=
    fun n => by unfold LiqProvision.Oligopoly.odeArg; ring
  have hcore : ∀ n, LiqProvision.Oligopoly.odeCore M (deriv P) n =
      odeNumA M.K M.γc M.γd (LiqProvision.Oligopoly.condMean M) n (deriv P n) := fun n => by
    unfold LiqProvision.Oligopoly.odeCore odeNumA; rw [harg]
  have hnum : ∀ n, LiqProvision.Oligopoly.odeNum M (deriv P) n =
      ((M.K : ℝ) - 1) * M.γc * odeNumA M.K M.γc M.γd (LiqProvision.Oligopoly.condMean M) n (deriv P n) := fun n => by
    unfold LiqProvision.Oligopoly.odeNum; rw [hcore]
  have hdenM : ∀ n, LiqProvision.Oligopoly.odeDenNeg M (deriv P) n =
      odeDenMinus M.K M.γc M.γd (LiqProvision.Oligopoly.dens M) (LiqProvision.Oligopoly.condMean M) n (deriv P n) := fun n => by
    unfold LiqProvision.Oligopoly.odeDenNeg odeDenMinus LiqProvision.Oligopoly.cdf effCDF; rw [harg, hcore]
  have hdenP : ∀ n, LiqProvision.Oligopoly.odeDenPos M (deriv P) n =
      odeDenPlus M.K M.γc M.γd (LiqProvision.Oligopoly.dens M) (LiqProvision.Oligopoly.condMean M) n (deriv P n) := fun n => by
    unfold LiqProvision.Oligopoly.odeDenPos odeDenPlus LiqProvision.Oligopoly.surv effSurvival; rw [harg, hcore]
  unfold LiqProvision.Oligopoly.ODEHolds
  simp only [hnum, hdenM, hdenP]
  exact ⟨(isOligopolyODESol_iff.mp hsol).2.2.1, (isOligopolyODESol_iff.mp hsol).2.2.2⟩

end LiqProvLem36

open LiqProvision.Oligopoly

theorem solution (M : Params) (hS : M.Standing) (h21 : M.Assumption21) (P : ℝ → ℝ)
    (hP : IsSymNE M P) : ODEHolds M (deriv P) :=
  LiqProvLem36.lemma_3_6_impl M hS h21 P hP

