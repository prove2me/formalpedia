-- Prove2me | Theorems.hex_3b.hex_96.Thm_Renaud2019_Parisian_Bridges_deterministicPathPayoffRestart
-- name    : Renaud2019.Parisian.Bridges.deterministicPathPayoffRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:55:56.434523+00:00
-- url     : https://prove2.me/theorems/3b967db9-d896-5c42-9fdc-6a47ec75c905
-- title:
--   Expected payoff after an independent deterministic restart
-- statement:
--   Use the genuine future-path product law and Tonelli to replace the future path by an independent copy.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_fd.hex_49.Thm_Renaud2019_Parisian_Bridges_deterministicFutureProductPoly
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal

theorem Renaud2019.Parisian.Bridges.deterministicPathPayoffRestart {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s : ℝ≥0) (H : Ω → E) (hH : Measurable[𝓕 s] H)
    (G : E × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ w, G (H w,fun u => L.X (s+u) w - L.X s w) ∂P) =
      ∫⁻ w, ∫⁻ z, G (H w, fun u => L.X u z) ∂P ∂P := by sorry
