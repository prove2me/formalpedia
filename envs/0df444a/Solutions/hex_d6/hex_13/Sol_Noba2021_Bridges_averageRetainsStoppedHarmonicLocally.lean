-- Prove2me | solution 1 for Noba2021.Bridges.averageRetainsStoppedHarmonicLocally
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:37:41.842486+00:00
-- url     : https://prove2.me/submissions/2a8415d2-67db-491a-91af-bf08ea890e8d

import Theorems.hex_e9.hex_ad.Thm_Noba2021_Bridges_averageRetainsStoppedHarmonic
import Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (Z b : Ω → ℝ) (hZ : Measurable Z) (hZI : Integrable Z P) (hb : Measurable b)
    (hb₀ : ∀ ω, 0 ≤ b ω) (hb₁ : ∀ ω, b ω ≤ 1) (l u ε : ℝ) (hε : 0 < ε)
    (h : ∀ y∈Icc l u, w y = ∫ ω, b ω*w (y+Z ω) ∂P) :
    let A (y : ℝ) := (∫ s in ε..2*ε, w (y+s))/ε
    ∀ x∈Icc l (u-2*ε), A x = ∫ ω, b ω*A (x+Z ω) ∂P := by
  dsimp only
  let μ := ENNReal.ofReal (ε⁻¹) • (volume.restrict (Ioc ε (2*ε)) : Measure ℝ)
  obtain ⟨hP,hμ,hInt,hAvg⟩ := Noba2021.Bridges.positiveAverageMeasure ε hε
  letI : IsProbabilityMeasure μ := hP
  have hh : Integrable (fun s : ℝ => s) μ := hInt _ (continuous_id.intervalIntegrable _ _)
  intro x hx
  have H : ∀ᵐ s ∂μ, w (x+s)=∫ ω, b ω*w (x+s+Z ω) ∂P := by
    filter_upwards [hμ] with s hs
    exact h _ ⟨by linarith [hx.1,hs.1],by linarith [hx.2,hs.2]⟩
  have result := (Noba2021.Bridges.averageRetainsStoppedHarmonic P μ hh w L hw Z b hZ hZI hb hb₀ hb₁ x H).2
  dsimp only at result
  have hA (y : ℝ) : (∫ s, w (y+s) ∂μ)=(∫ s in ε..2*ε, w (y+s))/ε := hAvg _
  simp_rw [hA] at result
  exact result
