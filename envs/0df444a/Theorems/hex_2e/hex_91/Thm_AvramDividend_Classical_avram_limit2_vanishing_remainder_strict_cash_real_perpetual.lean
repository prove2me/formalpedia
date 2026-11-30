-- Prove2me | Theorems.hex_2e.hex_91.Thm_AvramDividend_Classical_avram_limit2_vanishing_remainder_strict_cash_real_perpetual
-- name    : AvramDividend.Classical.avram_limit2_vanishing_remainder_strict_cash_real_perpetual
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-05T11:53:42.567982+00:00
-- url     : https://prove2.me/theorems/2e91022c-bc0c-421b-85f6-f1ae97f40b7a
-- title:
--   Strict positive original stopped cash with vanishing error yields perpetual L1 signed payout
-- statement:
--   For true original paymentTimes(ruinTime) intersect strict positive Iio(n+1) horizons, nonnegative terminal cash budgets with residual errors eventually less than any positive NNReal imply the full original perpetual dividend value bound. The strict intervals are monotone and cofinal, preserving time zero and all finite dividend atoms in later windows. Compare any fixed horizon with the error at arbitrarily late horizons and apply pinned ENNReal.le_of_forall_pos_le_add, then the accepted strict exhaustion theorem and genuine real Stieltjes L1 identity.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_00.hex_01.Thm_AvramDividend_Classical_avram_limit2_original_strict_positive_integer_horizon_exhaustion
import Theorems.hex_98.hex_06.Thm_AvramDividend_Classical_avram_wave7_03_original_perpetual_signed_stieltjes_L1_and_exact_outer_mean_of_finite

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem AvramDividend.Classical.avram_limit2_vanishing_remainder_strict_cash_real_perpetual
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (error : ℕ → ℝ≥0∞)
    (hError : ∀ ε : ℝ≥0, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → error n ≤ (ε : ℝ≥0∞))
    (hBudget : ∀ n : ℕ, ∃ Terminal : Ω → ℝ≥0∞,
      (∫⁻ ω, ((∫⁻ t in paymentTimes (ruinTime X x D ω) ∩
        Iio (((n + 1 : ℕ) : ℝ)),
        ENNReal.ofReal (Real.exp (-(q * t)))
          ∂(dividendMeasure D ω)) + Terminal ω) ∂P) ≤ B + error n) :
    dividendValue X q x D ≤ B ∧
    Integrable (fun ω : Ω =>
      ∫ t in paymentTimes (ruinTime X x D ω),
        Real.exp (-(q * t)) ∂(dividendMeasure D ω)) P ∧
    dividendValue X q x D =
      ENNReal.ofReal (∫ ω,
        (∫ t in paymentTimes (ruinTime X x D ω),
          Real.exp (-(q * t)) ∂(dividendMeasure D ω)) ∂P) := by sorry
