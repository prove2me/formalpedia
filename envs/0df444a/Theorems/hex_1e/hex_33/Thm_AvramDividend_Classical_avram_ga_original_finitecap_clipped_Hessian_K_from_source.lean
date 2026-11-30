-- Prove2me | Theorems.hex_1e.hex_33.Thm_AvramDividend_Classical_avram_ga_original_finitecap_clipped_Hessian_K_from_source
-- name    : AvramDividend.Classical.avram_ga_original_finitecap_clipped_Hessian_K_from_source
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-16T17:55:08.894212+00:00
-- url     : https://prove2.me/theorems/1e33e963-f010-4469-b18f-b8364a996819
-- title:
--   Original stopped finite-cap Gaussian Hessian uniform bound from existing source hypotheses
-- statement:
--   The original source assumptions q>=0, C finite positive, w C2 on (0,C), strict positive floor δ and rational cutoff b=C.toReal*(j+1)/(j+2) imply a deterministic uniform bound on the exact discounted clipped postpayment second derivative on all active stopped physical full-grid cells. This is the precise hBound premise for Proved 7e470c61 and does not require top-cap regularity.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Topology

theorem AvramDividend.Classical.avram_ga_original_finitecap_clipped_Hessian_K_from_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C : ℝ≥0∞)
    (hC : 0 < C) (hFiniteCap : C ≠ ⊤)
    (hw : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (q : ℝ) (hq : 0 ≤ q) (n j : ℕ)
    (ρ : Ω → ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (hFloor : ∀ ω (t : ℝ≥0), 0 < t → t < ρ ω →
      δ ≤ riskProcess X x D t ω) :
    let b : ℝ := C.toReal * (((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ))
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (ω : Ω) (i : ℕ),
      let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
      let s : ℝ≥0 := (i : ℝ≥0) * Δ
      i < m → s < ρ ω → s + Δ ≤ ρ ω →
      |Real.exp (-(q * (s : ℝ))) *
        (if x + X.X s ω - rightLimit D s ω ≤ b
        then iteratedDeriv 2 w (x + X.X s ω - rightLimit D s ω)
        else 0)| ≤ K := by sorry
