-- Prove2me | solution 1 for AvramDividend.Classical.avram_p4_f4_mixed_gaussian_jump_top_cap_ennreal_expected_budget
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-06T06:23:36.290713+00:00
-- url     : https://prove2.me/submissions/76e2c881-8119-4c8c-88bb-76f6171a7251
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Stopping
import Theorems.hex_3e.hex_bf.Thm_AvramDividend_Classical_avram_p4_f4_mixed_gaussian_jump_positive_clock_weighted_budget
import Theorems.hex_9b.hex_1b.Thm_AvramDividend_Classical_avram_p4_f4_original_natural_clock_three_signs
import Theorems.hex_11.hex_fb.Thm_AvramDividend_Classical_avram_p4_f3_original_positive_clock_budget_to_signed_source
import Theorems.hex_44.hex_41.Thm_AvramDividend_Classical_avram_p4_e_localise_original_exact_terminal_L1_from_source_levy_probability
import Theorems.hex_36.hex_b4.Thm_AvramDividend_Classical_avram_limit2_integrable_nonnegative_real_grid_to_ennreal_budget
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0) (q : ℝ) (hq : 0 < q)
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
    (hTop : C = ⊤) :
    (∫⁻ ω, ENNReal.ofReal (Term ω + Cash ω) ∂P) ≤
      ENNReal.ofReal (w x) := by
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨hwx, hTermPos, hCashPos⟩ :=
    AvramDividend.Classical.avram_p4_f4_original_natural_clock_three_signs
      X hX hBV q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop
      W Cash Term hW hCash hTerm hTermMeas hCashI
  have hZeroMeas : MeasurableSet {ω | τ ω = 0} := by
    have hzero : MeasurableSet {ω | (τ ω : ℝ) = 0} :=
      measurableSet_eq_fun hτmeas measurable_const
    simpa using hzero
  have hPositive :
      (∫⁻ ω in {ω | τ ω ≠ 0}, ENNReal.ofReal (Term ω + Cash ω) ∂P) ≤
        ENNReal.ofReal (w x) * P {ω | τ ω ≠ 0} :=
    AvramDividend.Classical.avram_p4_f4_mixed_gaussian_jump_positive_clock_weighted_budget X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm hTermMeas hCashI hTop
  obtain ⟨M, G, H, hMI, hGI, hHI, hMzero, hGH, hUpper⟩ :=
    AvramDividend.Classical.avram_p4_f3_original_positive_clock_budget_to_signed_source
      X x q w C D hD hjump τ W Cash Term hW hCash hTerm hZeroMeas
      hwx hTermMeas hCashI hTermPos hCashPos hPositive
  have hTermI : Integrable Term P :=
    AvramDividend.Classical.avram_p4_e_localise_original_exact_terminal_L1_from_source_levy_probability
      X x C D hD hxc q τ W hW w hw0 hw_cont hw_neg hw_smooth hw_grad
      Term Cash M G H hTerm hTermMeas hCashI hMI hGI hHI hUpper
  have hSumI : Integrable (fun ω => Term ω + Cash ω) P := hTermI.add hCashI
  have hUpperShort : ∀ᵐ ω ∂P, Term ω + Cash ω ≤ w x + M ω := by
    filter_upwards [hUpper, hGH] with ω hu hg
    linarith
  have hMean : (∫ ω, Term ω + Cash ω ∂P) ≤ w x := by
    calc
      (∫ ω, Term ω + Cash ω ∂P) ≤ (∫ ω, w x + M ω ∂P) :=
        integral_mono_ae hSumI ((integrable_const _).add hMI) hUpperShort
      _ = (∫ ω, (w x : ℝ) ∂P) + (∫ ω, M ω ∂P) := by
        exact integral_add (integrable_const _) hMI
      _ = w x + (∫ ω, M ω ∂P) := by simp
      _ = w x := by rw [hMzero]; ring
  have hSumPos : ∀ᵐ ω ∂P, 0 ≤ Term ω + Cash ω := by
    filter_upwards [hTermPos, hCashPos] with ω ht hc
    linarith
  exact (AvramDividend.Classical.avram_limit2_integrable_nonnegative_real_grid_to_ennreal_budget
    (fun _ ω => Term ω + Cash ω) (w x) (fun _ => hSumI)
    (fun _ => hSumPos) (fun _ => hMean)) 0
