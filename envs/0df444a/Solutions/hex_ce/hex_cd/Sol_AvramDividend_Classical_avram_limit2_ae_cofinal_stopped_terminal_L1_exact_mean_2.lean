-- Prove2me | solution 2 for AvramDividend.Classical.avram_limit2_ae_cofinal_stopped_terminal_L1_exact_mean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T09:55:24.178801+00:00
-- url     : https://prove2.me/submissions/04778409-ee9b-4c00-8163-d37eb0f3f0a4

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_a8.hex_ff.Thm_AvramDividend_Classical_avram_wave7_19_original_ae_cofinal_stopped_ito_terminal_payoff_budget
import Theorems.hex_dc.hex_93.Thm_AvramDividend_Classical_dividendValue_le_of_uniform_truncated_bounds
import Theorems.hex_98.hex_06.Thm_AvramDividend_Classical_avram_wave7_03_original_perpetual_signed_stieltjes_L1_and_exact_outer_mean_of_finite

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/-- Almost-sure cofinal original stopped cash-plus-terminal budgets control
    the perpetual value and the genuine real Stieltjes payout in L1. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (σ : ℕ → Ω → ℝ≥0∞)
    (hσmeas : ∀ k : ℕ, Measurable (σ k))
    (hσmono : ∀ ω : Ω, Monotone (fun k : ℕ => σ k ω))
    (hSup : ∀ᵐ ω ∂P, (⨆ k : ℕ, σ k ω) = ruinTime X x D ω)
    (Terminal : ℕ → Ω → ℝ≥0∞)
    (hStopped : ∀ n k : ℕ,
      (∫⁻ ω, ((∫⁻ t in paymentTimes (σ k ω) ∩ Iic (n : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t)))
          ∂(dividendMeasure D ω)) +
        Terminal k ω) ∂P) ≤ B) :
    dividendValue X q x D ≤ B ∧
    Integrable (fun ω : Ω =>
      ∫ t in paymentTimes (ruinTime X x D ω),
        Real.exp (-(q * t)) ∂(dividendMeasure D ω)) P ∧
    dividendValue X q x D =
      ENNReal.ofReal
        (∫ ω, (∫ t in paymentTimes (ruinTime X x D ω),
          Real.exp (-(q * t)) ∂(dividendMeasure D ω)) ∂P) := by
  have hBound : dividendValue X q x D ≤ B := by
    apply dividendValue_le_of_uniform_truncated_bounds X q x D hD B
    intro n
    exact avram_wave7_19_original_ae_cofinal_stopped_ito_terminal_payoff_budget
      X q x (n : ℝ) D hD.1 σ hσmeas hσmono hSup Terminal B (hStopped n)
  have hFinite : dividendValue X q x D < ⊤ :=
    lt_of_le_of_lt hBound hB
  exact ⟨hBound,
    avram_wave7_03_original_perpetual_signed_stieltjes_L1_and_exact_outer_mean_of_finite
      X x D hD.1 q hFinite⟩
