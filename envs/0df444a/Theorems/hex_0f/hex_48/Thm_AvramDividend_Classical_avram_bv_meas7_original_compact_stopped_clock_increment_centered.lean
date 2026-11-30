-- Prove2me | Theorems.hex_0f.hex_48.Thm_AvramDividend_Classical_avram_bv_meas7_original_compact_stopped_clock_increment_centered
-- name    : AvramDividend.Classical.avram_bv_meas7_original_compact_stopped_clock_increment_centered
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-06T08:48:30.780943+00:00
-- url     : https://prove2.me/theorems/0f48f2b4-7448-492d-a72d-733868072f74
-- title:
--   Genuine original compact BV stopped compensated jump increment is L1 centred
-- statement:
--   For the unchanged original spectrally negative BV Levy process and actual admissible dividend D, take two arbitrary bounded deterministic physical clocks T0 and T1 and the same compact predictable original pre-reserve band at index n. The difference between literal intrinsic X.X negative-jump compensated source integrals (with true X.nu), each stopped at its own original ruin-truncated clock, is integrable and exactly mean zero under the original P. The result is suitable for splitting the physical time grid into centred source increments, and assumes no separate adaptedness, finite-activity, integrability or mean-zero premise.
-- source:
--   Genuine stopped original-source clock-increment reduction from accepted/public theorem 3221b81c at T0 and T1. Integrability is closed under subtraction and linearity of integrals gives zero mean. The source expression is exactly the original controlled X.X jump measure and X.nu compensator for the same compact pre-reserve index, not a proxy. This does not assert the physical cash/contact identity or a vanishing mesh error.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_32.hex_21.Thm_AvramDividend_Classical_avram_bv_meas7_original_indexed_compact_separate_source

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Classical
noncomputable section

theorem AvramDividend.Classical.avram_bv_meas7_original_compact_stopped_clock_increment_centered
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (x : ℝ) (C : ℝ≥0∞) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsAdmissibleLe X x C D)
    (w : ℝ → ℝ) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (q : ℝ) (hq : 0 ≤ q)
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (a b : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 2)
    (hab : ∀ n, a n ≤ b n)
    (hBand : ∀ n, Icc (a n / 2) (b n) ⊆
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (n : ℕ) (T₀ T₁ : ℝ≥0) :
    let M : ℝ≥0 → Ω → ℝ := fun S ω =>
      let τ : Ω → ℝ≥0 := fun ω' =>
        (min (ruinTime X x D ω') (S : ℝ≥0∞)).toNNReal
      let E : Set (ℝ≥0 × Ω) := {p |
        (p.1 : ℝ≥0∞) ≤ (τ p.2 : ℝ≥0∞) ∧
        Function.leftLim
          (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1 ∈ Icc (a n) (b n)}
      let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
        if p.1 ∈ E ∧ p.2 < 0 then
          Real.exp (-(q * (p.1.1 : ℝ))) *
          (w (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1 + p.2) -
           w (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1))
        else 0
      let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
        if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) then G p else 0
      let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω' =>
        ((Measure.count.restrict
          {u : ℝ≥0 | 0 < u ∧
            X.X u ω' - Function.leftLim (fun v : ℝ≥0 => X.X v ω') u ≠ 0}).map
          (fun u : ℝ≥0 => (u,
            X.X u ω' - Function.leftLim (fun v : ℝ≥0 => X.X v ω') u)))
      (∫ p, H ((p.1, ω), p.2) ∂(NX ω)) -
      (∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 (S : ℝ))).map Real.toNNReal))
    Integrable (fun ω => M T₁ ω - M T₀ ω) P ∧
      (∫ ω, M T₁ ω - M T₀ ω ∂P) = 0 := by sorry
