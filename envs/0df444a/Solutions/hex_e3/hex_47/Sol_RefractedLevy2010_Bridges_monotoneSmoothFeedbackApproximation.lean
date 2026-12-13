-- Prove2me | solution 1 for RefractedLevy2010.Bridges.monotoneSmoothFeedbackApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:22:20.795389+00:00
-- url     : https://prove2.me/submissions/2e76359b-542f-470a-ad09-46ddb04fe2de

import Mathlib
import Theorems.hex_73.hex_a8.Thm_RefractedLevy2010_Bridges_monotoneIntegralFeedbackStability

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem solution (F U : ℝ → ℝ) (hU : Measurable U)
    (δ T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (q : ℝ → ℝ) (hq : Measurable q) (hq0 : ∀ z, 0 ≤ q z) (hq1 : ∀ z, q z ≤ 1)
    (r : ℕ → ℝ → ℝ) (hr : ∀ n, Measurable (r n)) (hrMono : ∀ n, Monotone (r n))
    (hr0 : ∀ n z, 0 ≤ r n z) (hr1 : ∀ n z, r n z ≤ 1)
    (hrlim : ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (q z)))
    (V : ℕ → ℝ → ℝ) (hV : ∀ n, Measurable (V n))
    (heq : ∀ s ∈ Icc 0 T, U s = F s - δ * ∫ t in (0 : ℝ)..s, q (U t))
    (hveq : ∀ n, ∀ s ∈ Icc 0 T, V n s = F s - δ * ∫ t in (0 : ℝ)..s, r n (V n t)) :
    Tendsto (fun n => V n T) atTop (𝓝 (U T)) := by
  have integr (f : ℝ → ℝ) (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z)
      (h1 : ∀ z, f z ≤ 1) (a b : ℝ) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hf.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 t), abs_one]
        using (h1 t))
  let E : ℕ → ℝ → ℝ := fun n t => r n (U t) - q (U t)
  have hE (n : ℕ) : Measurable (E n) := ((hr n).comp hU).sub (hq.comp hU)
  have hE1 (n : ℕ) (t : ℝ) : |E n t| ≤ 1 := by
    dsimp [E]
    exact abs_le.mpr ⟨by linarith [hr0 n (U t), hq1 (U t)],
      by linarith [hr1 n (U t), hq0 (U t)]⟩
  have herr : Tendsto (fun n => ∫ t in (0 : ℝ)..T, |E n t|) atTop (𝓝 0) := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := T) (μ := volume)]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun n => (hE n).abs.aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun t _ => by
        simpa only [Real.norm_eq_abs, abs_abs] using hE1 n t
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t _ => ?_
      simpa only [sub_self, abs_zero] using (hrlim (U t)).sub_const (q (U t)) |>.abs
  have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      |δ * ∫ t in (0 : ℝ)..s, E n t| ≤ δ * ∫ t in (0 : ℝ)..T, |E n t| := by
    rw [abs_mul, abs_of_nonneg hδ]
    refine mul_le_mul_of_nonneg_left ?_ hδ
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (f := E n) hs.1 (μ := volume)
    refine (by simpa only [Real.norm_eq_abs] using hnorm : |∫ t in (0 : ℝ)..s, E n t| ≤
      ∫ t in (0 : ℝ)..s, |E n t|).trans ?_
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set
      ((integr _ (hE n).abs (fun _ => abs_nonneg _) (hE1 n) 0 T).1)
      (Eventually.of_forall fun t => abs_nonneg _) (Eventually.of_forall fun _ ht => ⟨ht.1, ht.2.trans hs.2⟩)
  have hqe := integr _ (hq.comp hU) (fun z => hq0 _) (fun z => hq1 _)
  have hre (n : ℕ) := integr _ ((hr n).comp hU) (fun _ => hr0 n _) (fun _ => hr1 n _)
  have hve (n : ℕ) := integr _ ((hr n).comp (hV n)) (fun _ => hr0 n _) (fun _ => hr1 n _)
  have hεlim : Tendsto (fun n => δ * ∫ t in (0 : ℝ)..T, |E n t|) atTop (𝓝 0) := by
    simpa only [mul_zero] using herr.const_mul δ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, δ * (∫ t in (0 : ℝ)..T, |E n t|) < ε/3 :=
    (tendsto_order.mp hεlim).2 _ (by positivity)
  filter_upwards [hsmall] with n hn
  have hg (s : ℝ) (hs : s ∈ Icc 0 T) :
      |F s - (F s + δ * ∫ t in (0 : ℝ)..s, E n t)| ≤ ε/3 := by
    have h := hbound n s hs
    calc
      _ = |δ * ∫ t in (0 : ℝ)..s, E n t| := by rw [sub_add_cancel_left, abs_neg]
      _ ≤ _ := h.trans hn.le
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      U s = (F s + δ * ∫ t in (0 : ℝ)..s, E n t) - δ * ∫ t in (0 : ℝ)..s, r n (U t) := by
    rw [heq s hs]
    change _ = (F s + δ * ∫ t in (0 : ℝ)..s, (r n (U t) - q (U t))) -
      δ * ∫ t in (0 : ℝ)..s, r n (U t)
    have hi : (∫ t in (0 : ℝ)..s, r n (U t) - q (U t)) =
      (∫ t in (0 : ℝ)..s, r n (U t)) - ∫ t in (0 : ℝ)..s, q (U t) :=
      intervalIntegral.integral_sub (hre n 0 s) (hqe 0 s)
    rw [hi]
    ring
  have hb := RefractedLevy2010.Bridges.monotoneIntegralFeedbackStability F
    (fun s => F s + δ * ∫ t in (0 : ℝ)..s, E n t) (V n) U (r n) (hrMono n)
    δ T (ε/3) hδ hT (by positivity) (hve n) (hre n) (hveq n) he hg T ⟨hT, le_rfl⟩
  rw [Real.dist_eq]
  linarith
