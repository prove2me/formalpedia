-- Prove2me | solution 6 for AvramDividend.Classical.avram_p4_f5_original_stopped_fatou_localisation_certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-06T10:09:54.224373+00:00
-- url     : https://prove2.me/submissions/ddca04cb-9aa2-4b71-bf92-ad3b6f17a730
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Stopping
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_1a.hex_91.Thm_AvramDividend_Classical_avram_f12_original_infinitecap_exact_stopped_clock_localisation
import Theorems.hex_0c.hex_ef.Thm_AvramDividend_Classical_avram_f8_original_compact_total_reward_measurable
import Theorems.hex_0c.hex_fb.Thm_AvramDividend_Classical_avram_f9_original_compact_terminal_integrable_finite_cap
import Theorems.hex_9b.hex_1b.Thm_AvramDividend_Classical_avram_p4_f4_original_natural_clock_three_signs
import Theorems.hex_1d.hex_87.Thm_AvramDividend_Classical_avram_p4_f4_original_fatou_uniform_stopped_clock_HJB_budget
import Theorems.hex_8e.hex_85.Thm_AvramDividend_Classical_avram_ubv_loc6_infinitecap_candidate_globally_nonnegative

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Assemble original finite/top cap spatial clocks from genuine source results.
    Only the original stopped HJB expectation bridge remains open. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermMeas : AEStronglyMeasurable Term P)
    (hCashI : Integrable Cash P)
    :
    ∃ (σ : ℕ → Ω → ℝ≥0) (F : ℕ → Ω → ℝ),
      0 ≤ w x ∧
      (∀ k, IsStoppingTime 𝓕.rightCont
        (fun ω => (σ k ω : WithTop ℝ≥0))) ∧
      (∀ k ω, σ k ω ≤ τ ω) ∧
      (∀ k ω, F k ω =
        Real.exp (-(q * (σ k ω : ℝ))) *
          w (if σ k ω = 0 ∨
                (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
              x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
            else riskProcess X x D (σ k ω) ω) +
        (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
          ENNReal.ofReal (Real.exp (-(q * s)))
          ∂(dividendMeasure D ω)).toReal) ∧
      (∀ k, Measurable (F k)) ∧
      (∀ k, Integrable (F k) P) ∧
      (∀ k, 0 ≤ᵐ[P] F k) ∧
      (∀ᵐ ω ∂P, Tendsto
        (fun k => ENNReal.ofReal (F k ω)) atTop
        (𝓝 (ENNReal.ofReal (Term ω + Cash ω)))) ∧
      (∀ k, (∫ ω, F k ω ∂P) ≤ w x) := by
  obtain ⟨hW0, hTermNN, hCashNN⟩ :=
    avram_p4_f4_original_natural_clock_three_signs
      X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn
      τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
      hTermMeas hCashI
  by_cases hTop : C = ⊤
  · obtain ⟨σ, F, hs, hle, hform, hm, hi, hconv⟩ :=
      avram_f12_original_infinitecap_exact_stopped_clock_localisation
        X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth
        hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn
        τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
        hTermMeas hCashI hTop
    have hwNN : ∀ y : ℝ, 0 ≤ w y :=
      avram_ubv_loc6_infinitecap_candidate_globally_nonnegative
        C hC w hw0 hw_cont hw_neg hw_smooth hw_grad hTop
    have hp (k : ℕ) : 0 ≤ᵐ[P] F k := by
      filter_upwards [] with ω
      rw [hform k ω]
      exact add_nonneg
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (hwNN _))
        ENNReal.toReal_nonneg
    refine ⟨σ, F, hW0, hs, hle, hform, hm, hi, hp, hconv, ?_⟩
    exact avram_p4_f4_original_fatou_uniform_stopped_clock_HJB_budget
      X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn
      τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
      hTermMeas hCashI σ F hs hle hform hm hi hp
  · let σ : ℕ → Ω → ℝ≥0 := fun _ => τ
    let F : ℕ → Ω → ℝ := fun _ ω => Term ω + Cash ω
    have hs (k : ℕ) : IsStoppingTime 𝓕.rightCont
        (fun ω => (σ k ω : WithTop ℝ≥0)) := hτstop
    have hle (k : ℕ) (ω : Ω) : σ k ω ≤ τ ω := le_rfl
    have hform (k : ℕ) (ω : Ω) :
        F k ω = Real.exp (-(q * (σ k ω : ℝ))) *
          w (if σ k ω = 0 ∨ (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
              x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
            else riskProcess X x D (σ k ω) ω) +
          (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
            ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal := by
      dsimp [F, σ]
      rw [hTerm ω, hW ω, hCash ω]
    have hm (k : ℕ) : Measurable (F k) := by
      change Measurable (fun ω => Term ω + Cash ω)
      exact (avram_f8_original_compact_total_reward_measurable
        X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth
        hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn
        τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
        hTermMeas hCashI)
    have hi (k : ℕ) : Integrable (F k) P := by
      change Integrable (fun ω => Term ω + Cash ω) P
      exact (avram_f9_original_compact_terminal_integrable_finite_cap
        X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth
        hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn
        τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
        hTermMeas hCashI hTop).add hCashI
    have hp (k : ℕ) : 0 ≤ᵐ[P] F k := by
      filter_upwards [hTermNN, hCashNN] with ω ht hc
      exact add_nonneg ht hc
    have hconv : ∀ᵐ ω ∂P, Tendsto
        (fun k => ENNReal.ofReal (F k ω)) atTop
        (𝓝 (ENNReal.ofReal (Term ω + Cash ω))) := by
      filter_upwards [] with ω
      exact tendsto_const_nhds
    refine ⟨σ, F, hW0, hs, hle, hform, hm, hi, hp, hconv, ?_⟩
    exact avram_p4_f4_original_fatou_uniform_stopped_clock_HJB_budget
      X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn
      τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm
      hTermMeas hCashI σ F hs hle hform hm hi hp
