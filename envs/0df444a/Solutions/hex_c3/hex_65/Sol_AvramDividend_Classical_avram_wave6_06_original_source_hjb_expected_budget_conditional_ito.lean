-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave6_06_original_source_hjb_expected_budget_conditional_ito
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-01T20:38:08.72294+00:00
-- url     : https://prove2.me/submissions/5bc40051-3886-408a-afea-851be7b0dd4a

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_9c.hex_f7.Thm_AvramDividend_Classical_avram_wave6_06_original_piecewise_terminal_nonnegative_bv_ubv
import Theorems.hex_1f.hex_06.Thm_AvramDividend_Classical_avram_wave6_06_original_cash_integrability_and_budget_from_ito
import Theorems.hex_e1.hex_45.Thm_AvramDividend_Classical_avram_wave6_06_original_bounded_clock_stieltjes_cash_ae_finite
import Theorems.hex_89.hex_e6.Thm_AvramDividend_Classical_avram_wave6_06_original_inclusive_random_clock_real_cash_budget_to_ennreal

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
noncomputable section

/-- Original Proposition 4(i) finite-horizon budget with exact BV/UBV smoothness,
HJB max equation and correct inclusive-clock terminal; only same-source stopped
Itô–Meyer data remain named hypotheses. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hw_smooth :
      (¬ X.BoundedVariation →
        ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
      (X.BoundedVariation →
        ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}))
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (τ : Ω → ℝ≥0) (T : ℝ≥0)
    (hτBound : ∀ ω, τ ω ≤ T)
    (hτ : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτruin : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (W Cash Term M G H : Ω → ℝ)
    (hW : ∀ ω, W ω =
      if (τ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω =
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermI : Integrable Term P)
    (hMI : Integrable M P) (hGI : Integrable G P) (hHI : Integrable H P)
    (hMzero : (∫ ω, M ω ∂P) = 0)
    (hGHnonpos : ∀ᵐ ω ∂P, G ω + H ω ≤ 0)
    (hIto : ∀ᵐ ω ∂P,
      Term ω + Cash ω = w x + M ω + G ω + H ω) :
    Integrable Cash P ∧
      (∫ ω, Term ω + Cash ω ∂P) ≤ w x ∧
      (∫ ω, Cash ω ∂P) ≤ w x ∧
      (∫⁻ ω, ∫⁻ s in
        paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω) ∂P) ≤
        ENNReal.ofReal (w x) := by
  have hw_grad :
      ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y := by
    intro y hy hyC
    have hmax := (hw_hjb y hy hyC).2
    have hle : 1 - deriv w y ≤ 0 := by
      calc
        1 - deriv w y ≤
            max (X.generator w y - q * w y) (1 - deriv w y) := le_max_right _ _
        _ = 0 := hmax
    linarith only [hle]
  have hTermNonneg :=
    avram_wave6_06_original_piecewise_terminal_nonnegative_bv_ubv
      X q w C hC hw0 hw_cont hw_neg hw_smooth hw_grad
      x hx hxc D hD τ W Term hW hTerm
  have hCashFinite :=
    avram_wave6_06_original_bounded_clock_stieltjes_cash_ae_finite
      X x C D hD q τ T hτBound
  letI : IsProbabilityMeasure P := X.isProbability
  have hGsumI : Integrable (fun ω => G ω + H ω) P := hGI.add hHI
  have hZeroI : Integrable (fun _ : Ω => (0 : ℝ)) P := integrable_const _
  have hZeroNonpos : ∀ᵐ ω ∂P, (0 : ℝ) ≤ 0 := by
    filter_upwards [] with ω
    exact le_rfl
  have hItoJoint : ∀ᵐ ω ∂P,
      Term ω + Cash ω = w x + M ω + (G ω + H ω) + 0 := by
    filter_upwards [hIto] with ω heq
    linarith only [heq]
  have hBudget :=
    avram_wave6_06_original_cash_integrability_and_budget_from_ito
      X x C D hD q hq τ T hτBound hτ hτruin
      W Cash Term M (fun ω => G ω + H ω) (fun _ => 0)
      hW hCash hCashFinite w hTerm hTermI hMI hGsumI hZeroI
      hTermNonneg hMzero hGHnonpos hZeroNonpos hItoJoint
  refine ⟨hBudget.1, hBudget.2.1, hBudget.2.2, ?_⟩
  exact avram_wave6_06_original_inclusive_random_clock_real_cash_budget_to_ennreal
    X x C D hD q τ Cash hCash hCashFinite
    hBudget.1 (w x) hBudget.2.2
