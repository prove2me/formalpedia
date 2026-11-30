-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave7_ubv_original_piecewise_stopped_terminal_positivepart_lintegral_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-01T19:46:18.233737+00:00
-- url     : https://prove2.me/submissions/4d435503-663e-4ce2-b6b1-99eb5ca83737

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_2b.hex_04.Thm_AvramDividend_Classical_avram_wave6_ubv_original_allcap_terminal_positive_part_domination
import Theorems.hex_9a.hex_e5.Thm_AvramDividend_Classical_avram_wave6_ubv_original_allcap_postpayment_positive_part_domination

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-! Discounted nonnegative positive-part expectation for Chat 06's exact
    piecewise source stopped reward, with the original bounded clock. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : ¬ X.BoundedVariation)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y)
    (x : ℝ) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (hτBound : ∀ ω, τ ω ≤ T)
    (hτ : IsStoppingTime 𝓕.rightCont
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτruin : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (W : Ω → ℝ)
    (hW : ∀ ω, W ω =
      if (τ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω) :
    (∫⁻ ω, ENNReal.ofReal (
      Real.exp (-(q * (τ ω : ℝ))) * max 0 (W ω)) ∂P) ≤
    (∫⁻ ω, ENNReal.ofReal (
      Real.exp (-(q * (τ ω : ℝ))) * w (W ω)) ∂P) := by
  apply lintegral_mono
  intro ω
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left
  · rw [hW ω]
    split_ifs with hpre
    · exact avram_wave6_ubv_original_allcap_postpayment_positive_part_domination
        X w C hw0 hw_cont hw_neg hw_smooth hw_grad
        x hxc D hD ω (τ ω)
    · exact avram_wave6_ubv_original_allcap_terminal_positive_part_domination
        X w C hw0 hw_cont hw_neg hw_smooth hw_grad
        x hxc D hD ω (τ ω)
  · exact le_of_lt (Real.exp_pos _)
end
