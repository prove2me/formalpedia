-- Prove2me | Theorems.hex_00.hex_a0.Thm_AvramDividend_Classical_avram_wave8_22_original_BV_time_enveloped_generator_L1_and_Fubini
-- name    : AvramDividend.Classical.avram_wave8_22_original_BV_time_enveloped_generator_L1_and_Fubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-03T08:05:17.39782+00:00
-- url     : https://prove2.me/theorems/00a0f6e2-2c28-4465-94b2-2eea2fbffc7c
-- title:
--   Original BV stopped physical generator dominated by time L1 envelope has Fubini and named drift L1
-- statement:
--   On the original Levy space and true stopped physical clock, an explicitly integrable deterministic time envelope g bounds the source generator product F, yielding F product L1, almost-everywhere stopped-fibre L1, named original Gdrift L1 and exact Fubini expectation. No martingale mean is assumed.
-- source:
--   Pinned Mathlib Integrable.comp_fst and Integrable.mono remote type evidence; accepted 16b94421 original BV physical generator stopped-fibre/Fubini.

import Mathlib
import Theorems.hex_16.hex_b9.Thm_AvramDividend_Classical_avram_wave8_22_original_BV_stopped_generator_product_L1_all_fibre_and_mean
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Classical
noncomputable section

theorem AvramDividend.Classical.avram_wave8_22_original_BV_time_enveloped_generator_L1_and_Fubini {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
  (q : ℝ) (w : ℝ → ℝ) (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
  (T : ℝ≥0) (μT : Measure ℝ≥0) [SFinite μT]
  (hTime : μT = (((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal))
  (A : Ω → Set ℝ≥0) (hAm : ∀ ω, MeasurableSet (A ω))
  (K : ℝ≥0 → Ω → ℝ)
  (hK : ∀ t ω, K t ω =
    Real.exp (-(q * (t : ℝ))) *
      (X.drift * deriv w (Function.leftLim
        (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t) +
      (∫ z in Iio (0 : ℝ),
        w (Function.leftLim (fun s : ℝ≥0 =>
            x + X.X s ω - rightLimit D s ω) t + z) -
        w (Function.leftLim (fun s : ℝ≥0 =>
            x + X.X s ω - rightLimit D s ω) t) ∂X.ν) -
      q * w (Function.leftLim (fun s : ℝ≥0 =>
        x + X.X s ω - rightLimit D s ω) t)))
  (F : (ℝ≥0 × Ω) → ℝ)
  (hF : ∀ p, F p = if p.1 ∈ A p.2 then K p.1 p.2 else 0)
  (hFmeas : AEStronglyMeasurable F (μT.prod P))
  (g : ℝ≥0 → ℝ) (hgI : Integrable g μT)
  (hFbound : ∀ᵐ p ∂(μT.prod P), ‖F p‖ ≤ ‖g p.1‖)
  (Gdrift : Ω → ℝ)
  (hGDef : ∀ᵐ ω ∂P, Gdrift ω = ∫ t in A ω, K t ω ∂μT) :
  Integrable F (μT.prod P) ∧
  (∀ᵐ ω ∂P, IntegrableOn (fun t => K t ω) (A ω) μT) ∧
  Integrable Gdrift P ∧
  (∫ ω, Gdrift ω ∂P) =
    (∫ p, F p ∂(μT.prod P)) := by sorry
