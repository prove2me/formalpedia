-- Prove2me | solution 1 for FoundationsML.ModelSelection.logistic_loss_psi_transform_excess_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:15:07.775327+00:00
-- url     : https://prove2.me/submissions/aa02663d-7246-45ca-a7f9-0d568c2d82d7

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_04.hex_ff.Thm_FoundationsML_ModelSelection_phi_zero_le_phi_loss_of_disagreement
import Theorems.hex_0d.hex_b5.Thm_FoundationsML_ModelSelection_excess_error_eq_bayes_score_indicator_diff
import Theorems.hex_c9.hex_cf.Thm_FoundationsML_ModelSelection_bayes_score_indicator_diff_eq_abs
import Theorems.hex_0a.hex_1e.Thm_FoundationsML_ModelSelection_logistic_phi_loss_pointwise_min

open MeasureTheory FoundationsML.ModelSelection

lemma lps_psi_convex : ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
    (fun θ : ℝ => ((1 + θ) * Real.log (1 + θ) + (1 - θ) * Real.log (1 - θ)) / (2 * Real.log 2)) := by
  have hl2 : 0 < 2 * Real.log 2 := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  refine ⟨convex_Icc 0 1, fun a ha b hb s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  have c1 := Real.convexOn_mul_log.2 (show (0:ℝ) ≤ 1 + a by linarith [ha.1])
    (show (0:ℝ) ≤ 1 + b by linarith [hb.1]) hs ht hst
  have c2 := Real.convexOn_mul_log.2 (show (0:ℝ) ≤ 1 - a by linarith [ha.2])
    (show (0:ℝ) ≤ 1 - b by linarith [hb.2]) hs ht hst
  simp only [smul_eq_mul] at c1 c2
  have e1 : s * (1 + a) + t * (1 + b) = 1 + (s * a + t * b) := by
    have : s = 1 - t := by linarith
    subst this; ring
  have e2 : s * (1 - a) + t * (1 - b) = 1 - (s * a + t * b) := by
    have : s = 1 - t := by linarith
    subst this; ring
  rw [e1] at c1; rw [e2] at c2
  rw [show s * (((1 + a) * Real.log (1 + a) + (1 - a) * Real.log (1 - a)) / (2 * Real.log 2)) +
      t * (((1 + b) * Real.log (1 + b) + (1 - b) * Real.log (1 - b)) / (2 * Real.log 2)) =
      (s * ((1 + a) * Real.log (1 + a)) + t * ((1 + b) * Real.log (1 + b)) +
          (s * ((1 - a) * Real.log (1 - a)) + t * ((1 - b) * Real.log (1 - b)))) /
          (2 * Real.log 2) by ring]
  apply div_le_div_of_nonneg_right _ hl2.le
  linarith

lemma lps_mul_log_two_mul (x : ℝ) : x * Real.log (2 * x) = x * Real.log 2 + x * Real.log x := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · rw [Real.log_mul (by norm_num) hx]; ring

lemma lps_psi_at (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ((1 + |2 * a - 1|) * Real.log (1 + |2 * a - 1|) + (1 - |2 * a - 1|) * Real.log (1 - |2 * a - 1|)) /
      (2 * Real.log 2) =
    1 - (-(a * Real.logb 2 a) - (1 - a) * Real.logb 2 (1 - a)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : (1 + |2 * a - 1|) * Real.log (1 + |2 * a - 1|) +
      (1 - |2 * a - 1|) * Real.log (1 - |2 * a - 1|) =
      2 * (a * Real.log (2 * a)) + 2 * ((1 - a) * Real.log (2 * (1 - a))) := by
    rcases le_total 0 (2 * a - 1) with hs | hs
    · rw [abs_of_nonneg hs]
      rw [show 1 + (2 * a - 1) = 2 * a by ring, show 1 - (2 * a - 1) = 2 * (1 - a) by ring]
      ring
    · rw [abs_of_nonpos hs]
      rw [show 1 + -(2 * a - 1) = 2 * (1 - a) by ring, show 1 - -(2 * a - 1) = 2 * a by ring]
      ring
  rw [key, lps_mul_log_two_mul, lps_mul_log_two_mul]
  simp only [Real.logb]
  field_simp
  ring

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    ((1 + (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η))) *
        Real.log (1 + (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η))) +
      (1 - (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η))) *
        Real.log (1 - (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)))) / (2 * Real.log 2) ≤
      ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX := by
  set ψ : ℝ → ℝ := fun θ =>
    ((1 + θ) * Real.log (1 + θ) + (1 - θ) * Real.log (1 - θ)) / (2 * Real.log 2) with hψ
  set Φl : ℝ → ℝ := fun t => Real.logb 2 (1 + Real.exp t) with hΦl
  set H : ℝ → ℝ := fun a => -(a * Real.logb 2 a) - (1 - a) * Real.logb 2 (1 - a) with hH
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D : X → Prop := fun x => (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
  let Z : X → ℝ := fun x => 2 * |BayesScore η x| * (if D x then (1 : ℝ) else 0)
  have hb_meas : Measurable (fun x => BayesScore η x) := by
    unfold BayesScore; fun_prop
  have hDmeas : MeasurableSet {x | D x} := by
    have h1 : MeasurableSet {x | h x < 0} := measurableSet_lt hh_meas measurable_const
    have h2 : MeasurableSet {x | 0 ≤ BayesScore η x} := measurableSet_le measurable_const hb_meas
    have h3 : MeasurableSet {x | 0 ≤ h x} := measurableSet_le measurable_const hh_meas
    have h4 : MeasurableSet {x | BayesScore η x < 0} := measurableSet_lt hb_meas measurable_const
    exact (h1.inter h2).union (h3.inter h4)
  have hZmeas : Measurable Z := by
    have : Measurable (fun x => if D x then (1 : ℝ) else 0) :=
      Measurable.ite hDmeas measurable_const measurable_const
    exact (measurable_const.mul hb_meas.abs).mul this
  have hb_le : ∀ x, |BayesScore η x| ≤ 1 / 2 := by
    intro x; unfold BayesScore; rw [abs_le]; constructor <;> linarith [(hη x).1, (hη x).2]
  have hZ01 : ∀ x, Z x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have := hb_le x
    have := abs_nonneg (BayesScore η x)
    simp only [Z]
    split_ifs <;> constructor <;> linarith
  have hZint : Integrable Z DX :=
    Integrable.of_bound hZmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ01 x).1]; exact (hZ01 x).2)
  -- ψ is continuous on [0,1]
  have hψcont : ContinuousOn ψ (Set.Icc 0 1) := by
    have hc : Continuous (fun y : ℝ => y * Real.log y) := Real.continuous_mul_log
    have : ψ = fun θ => ((fun y => y * Real.log y) (1 + θ) + (fun y => y * Real.log y) (1 - θ)) /
        (2 * Real.log 2) := rfl
    rw [this]
    exact (((hc.comp (continuous_const.add continuous_id)).add
      (hc.comp (continuous_const.sub continuous_id))).div_const _).continuousOn
  have hψmeas : Measurable ψ := by
    have hc : Continuous (fun y : ℝ => y * Real.log y) := Real.continuous_mul_log
    have : ψ = fun θ => ((fun y => y * Real.log y) (1 + θ) + (fun y => y * Real.log y) (1 - θ)) /
        (2 * Real.log 2) := rfl
    rw [this]
    exact (((hc.comp (continuous_const.add continuous_id)).add
      (hc.comp (continuous_const.sub continuous_id))).div_const _).measurable
  -- pointwise values of H on [0,1]
  have hH01 : ∀ a, 0 ≤ a → a ≤ 1 → 0 ≤ H a ∧ H a ≤ 1 := by
    intro a h0 h1
    have l1 : Real.logb 2 a ≤ 0 := Real.logb_nonpos (by norm_num) h0 h1
    have l2 : Real.logb 2 (1 - a) ≤ 0 := Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
    have up := (logistic_phi_loss_pointwise_min a h0 h1).1 0
    simp only [neg_zero, Real.exp_zero] at up
    have e : Real.logb 2 (1 + 1) = 1 := by norm_num
    rw [e] at up
    constructor
    · simp only [hH]; nlinarith [mul_nonneg h0 (neg_nonneg.mpr l1),
        mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a) (neg_nonneg.mpr l2)]
    · simp only [hH]; linarith
  have hψZ_bdd : ∀ x, |ψ (Z x)| ≤ 1 := by
    intro x
    by_cases hD : D x
    · have hZ : Z x = |2 * η x - 1| := by
        simp only [Z, if_pos hD, mul_one, BayesScore]
        rw [show 2 * η x - 1 = 2 * (η x - 1 / 2) by ring, abs_mul, abs_two]
      rw [hZ]
      have := lps_psi_at (η x) (hη x).1 (hη x).2
      simp only [hψ]; rw [this]
      have := hH01 (η x) (hη x).1 (hη x).2
      rw [abs_le]; simp only [hH] at this; constructor <;> linarith
    · have hZ : Z x = 0 := by simp only [Z, if_neg hD, mul_zero]
      simp [hψ, hZ]
  have hψZint : Integrable (ψ ∘ Z) DX :=
    Integrable.of_bound (hψmeas.comp hZmeas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hψZ_bdd x)
  have hR : ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) = ∫ x, Z x ∂DX := by
    rw [excess_error_eq_bayes_score_indicator_diff DX η hη_meas hη h hh_meas]
    congr 1; funext x
    have := bayes_score_indicator_diff_eq_abs (h x) (BayesScore η x)
    simp only [Z, D]
    rw [mul_assoc, this]; ring
  have hJ : ψ (∫ x, Z x ∂DX) ≤ ∫ x, ψ (Z x) ∂DX :=
    lps_psi_convex.map_integral_le hψcont isClosed_Icc
      (Filter.Eventually.of_forall hZ01) hZint hψZint
  have hHmeas : Measurable (fun x => H (η x)) := by
    simp only [hH, Real.logb]
    have hlog : Measurable Real.log := Real.measurable_log
    fun_prop
  have hHint : Integrable (fun x => H (η x)) DX := by
    refine Integrable.of_bound hHmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    have := hH01 (η x) (hη x).1 (hη x).2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hconvΦ : ConvexOn ℝ Set.univ Φl := by
    have hsp : ConvexOn ℝ Set.univ (fun t : ℝ => Real.log (1 + Real.exp t)) := by
      have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp t))
          (Real.exp t / (1 + Real.exp t)) t := fun t =>
        ((Real.hasDerivAt_exp t).const_add 1).log (by positivity)
      refine Monotone.convexOn_univ_of_deriv (fun t => (hd t).differentiableAt) ?_
      intro a b hab
      rw [(hd a).deriv, (hd b).deriv, div_le_div_iff₀ (by positivity) (by positivity)]
      have := Real.exp_le_exp.2 hab
      nlinarith
    have := hsp.smul (show (0:ℝ) ≤ (Real.log 2)⁻¹ by positivity)
    refine this.congr (fun t _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, hΦl, Real.logb]; ring
  have hmonoΦ : Monotone Φl := fun a b hab =>
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by have := Real.exp_le_exp.2 hab; linarith)
  have hpt : ∀ x, ψ (Z x) ≤ PhiLossPointwise η Φl x (h x) - H (η x) := by
    intro x
    have h0 := (hη x).1
    have h1 := (hη x).2
    have hlow : H (η x) ≤ PhiLossPointwise η Φl x (h x) := by
      have := (logistic_phi_loss_pointwise_min (η x) h0 h1).1 (h x)
      simp only [PhiLossPointwise, hΦl, hH]; exact this
    by_cases hD : D x
    · have hZ : Z x = |2 * η x - 1| := by
        simp only [Z, if_pos hD, mul_one, BayesScore]
        rw [show 2 * η x - 1 = 2 * (η x - 1 / 2) by ring, abs_mul, abs_two]
      have hdis : h x * BayesScore η x ≤ 0 := by
        rcases hD with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · exact mul_nonpos_of_nonpos_of_nonneg p1.le p2
        · exact mul_nonpos_of_nonneg_of_nonpos p1 p2.le
      have hΦ0 := phi_zero_le_phi_loss_of_disagreement η Φl hconvΦ hmonoΦ x (hη x) (h x) hdis
      have e : Φl 0 = 1 := by simp only [hΦl, Real.exp_zero]; norm_num
      rw [e] at hΦ0
      rw [hZ]
      have := lps_psi_at (η x) h0 h1
      simp only [hψ]; rw [this]
      simp only [hH] at hΦ0 ⊢
      linarith
    · have hZ : Z x = 0 := by simp only [Z, if_neg hD, mul_zero]
      simp only [hψ, hZ]
      norm_num
      linarith
  have hI : ∫ x, ψ (Z x) ∂DX ≤
      ExpectedPhiLoss DX η Φl h - ∫ x, H (η x) ∂DX := by
    unfold ExpectedPhiLoss
    rw [← integral_sub hh_int hHint]
    exact integral_mono hψZint (hh_int.sub hHint) hpt
  have := hJ.trans hI
  rw [← hR] at this
  exact this
