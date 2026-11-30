-- Prove2me | Theorems.hex_37.hex_87.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_random_stopped_signed_L1_of_named_cash
-- name    : AvramDividend.Classical.avram_p4_d_dividend_original_random_stopped_signed_L1_of_named_cash
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-04T18:56:55.652227+00:00
-- url     : https://prove2.me/theorems/37873306-97f1-4881-9281-5583e0d57554
-- title:
--   Canonical original P4-F named Cash witness yields random-stopped diffuse dividend remainder L1
-- statement:
--   Connect the original canonical P4-F pathwise named Cash witness and Integrable Cash P hypothesis directly to integrability of the original random ruin-stopped signed diffuse dividend gradient Stieltjes correction. Under exact source random-clock domination, compact strict-interior band and a.e. strong measurability of the signed correction, the pathwise Cash identity rewrites the previously proven exact L1-from-literal-Cash theorem. This supplies a P4-F-ready L1 witness without changing its formal statement or presuming the diffuse selector's measurability.
-- source:
--   Actual original P4-F hCash and hCashI premises and accepted random-clock diffuse signed L1 bound, using functional extensionality to rewrite the named Cash witness exactly.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_51.hex_99.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_random_stopped_signed_L1_of_cash
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_p4_d_dividend_original_random_stopped_signed_L1_of_named_cash
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (σ : Ω → ℝ≥0∞) (τ : Ω → ℝ≥0) (n : ℕ)
    (hτ : ∀ ω, τ ω ≤ (n : ℝ≥0))
    (ν : Ω → Measure ℝ) (hdom : ∀ ω, ν ω ≤ dividendMeasure D ω)
    (q : ℝ) (hq : 0 ≤ q) (C : ℝ≥0∞) (w : ℝ → ℝ)
    (hwC2 : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (a b : ℝ) (hab : a ≤ b)
    (hBand : Icc a b ⊆ {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hstate : ∀ ω, ∀ᵐ s ∂(ν ω).restrict
      (paymentTimes (σ ω) ∩ Iic (τ ω : ℝ)),
      x + Function.leftLim (fun r : ℝ≥0 => X.X r ω) s.toNNReal -
        rightLimit D s.toNNReal ω ∈ Icc a b)
    (Cash : Ω → ℝ)
    (hCash : ∀ ω, Cash ω =
      (∫⁻ s in paymentTimes (σ ω) ∩ Iic (τ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hCashI : Integrable Cash P)
    (hMeas : AEStronglyMeasurable (fun ω =>
      ∫ s in (paymentTimes (σ ω) ∩ Iic (τ ω : ℝ)),
        Real.exp (-(q * s)) *
          (1 - deriv w (x + Function.leftLim (fun r : ℝ≥0 => X.X r ω)
            s.toNNReal - rightLimit D s.toNNReal ω)) ∂(ν ω)) P) :
    Integrable (fun ω =>
      ∫ s in (paymentTimes (σ ω) ∩ Iic (τ ω : ℝ)),
        Real.exp (-(q * s)) *
          (1 - deriv w (x + Function.leftLim (fun r : ℝ≥0 => X.X r ω)
            s.toNNReal - rightLimit D s.toNNReal ω)) ∂(ν ω)) P := by sorry
