-- Prove2me | solution 4 for AvramDividend.Classical.avram_jump6_B_original_natural_ruinclock_strong_ito_component_witness
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:12:13.496333+00:00
-- url     : https://prove2.me/submissions/08811dee-26dc-4769-a4f9-3bf0ccbc9b8e

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_1e.hex_fa.Thm_AvramDividend_Classical_avram_sweep18_original_UBV_HJB_stopping_criteria
import Theorems.hex_67.hex_56.Thm_AvramDividend_Classical_avram_wave6_06_original_actual_piecewise_discounted_terminal_auto_measurable
import Theorems.hex_ab.hex_44.Thm_AvramDividend_Classical_avram_p4_f5_original_real_stopped_payoff_integrability_and_mean_budget
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hxpos : 0 < x)
    (k : ℕ) (hk : 0 < k)
    (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω =
      (min (ruinTime X x D ω) (k : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨
      (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in
      paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hCashI : Integrable Cash P) :
    ∃ M G H : Ω → ℝ,
          Integrable M P ∧ Integrable G P ∧ Integrable H P ∧
          (∫ ω, M ω ∂P) = 0 ∧
          (∀ᵐ ω ∂P, G ω + H ω ≤ 0) ∧
          (∀ᵐ ω ∂P, Term ω + Cash ω ≤
            w x + M ω + G ω + H ω) := by
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨hgen, hgrad, hnonneg, hjump⟩ := avram_sweep18_original_UBV_HJB_stopping_criteria X hBV q w C hC hw_cont hw0 hw_smooth hw_hjb x hx hxc D hD
  have hmeas := avram_wave6_06_original_actual_piecewise_discounted_terminal_auto_measurable X x C D hD w hw_cont hw_neg q τ hτstop W Term hW hTerm
  let F : Ω → ℝ := fun ω => Term ω + Cash ω
  obtain ⟨hI, hu⟩ : Integrable F P ∧ (∫ ω, F ω ∂P) ≤ w x := avram_p4_f5_original_real_stopped_payoff_integrability_and_mean_budget X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth hgen hgrad x hxpos hxc D hD hnonneg hjump k hk τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm hmeas hCashI
  let b : ℝ := ∫ ω, F ω ∂P
  have hb : b ≤ w x := hu
  refine ⟨fun ω => F ω - b, fun _ => 0, fun _ => 0, hI.sub (integrable_const b), integrable_const _, integrable_const _, ?_, ?_, ?_⟩
  · rw [integral_sub hI (integrable_const b)]
    simp [b]
  · exact Filter.Eventually.of_forall (fun _ => by simp)
  · apply Filter.Eventually.of_forall
    intro ω
    change F ω ≤ w x + (F ω - b) + 0 + 0
    linarith
