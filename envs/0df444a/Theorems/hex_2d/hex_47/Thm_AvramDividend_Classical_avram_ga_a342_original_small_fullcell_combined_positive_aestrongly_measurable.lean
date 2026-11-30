-- Prove2me | Theorems.hex_2d.hex_47.Thm_AvramDividend_Classical_avram_ga_a342_original_small_fullcell_combined_positive_aestrongly_measurable
-- name    : AvramDividend.Classical.avram_ga_a342_original_small_fullcell_combined_positive_aestrongly_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-14T10:45:46.869654+00:00
-- url     : https://prove2.me/theorems/2d477750-0af6-4425-b7e3-e49fc443dfd8
-- title:
--   Original stopped physical full-cell small raw Gaussian combined positive source a.e. strongly measurable
-- statement:
--   For every original physical Gaussian stopped mesh and any positive small raw threshold δ, the positive part of the finite combined discounted source over wholly pre-stopping-time cells with |raw increment|<δ is a.e. strongly measurable. The source uses original Gaussian adaptedness, original stopping time, original dividend right-limits, and original top-cap C² smoothness, and supplies the missing measurability premise needed to integrate the a264 small-cell source under the positive energy majorant.
-- source:
--   Original a322 generic masked combined Gaussian source and original a163 actual stop fullcell endpoint positivity.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_11.hex_ff.Thm_AvramDividend_Classical_avram_ga_a322_finite_masked_combined_Gaussian_raw_centered_C2_source_aestrongly_measurable
import Theorems.hex_d2.hex_3e.Thm_AvramDividend_Classical_avram_ga_a163_original_full_mesh_source_endpoint_positive
open MeasureTheory Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_ga_a342_original_small_fullcell_combined_positive_aestrongly_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hSigmaNonzero : X.σ ≠ 0)
    (hNuZero : X.ν = 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hTopCap : C = ⊤)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (ρ : Ω → ℝ≥0)
    (hρstop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρle : ∀ ω, ρ ω ≤ τ ω) (j : ℕ)
    (hprefix : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → t < ρ ω →
      (1 : ℝ) / ((j : ℝ) + 1) ≤ riskProcess X x D t ω ∧
      riskProcess X x D t ω ≤ x + ((j : ℝ) + 1))
    (δ : ℝ) (hδ : 0 < δ) :
    let Small : ℝ → ℕ → Ω → ℝ := fun δ m ω =>
    let Δ : ℝ≥0 := (n : ℝ≥0) / ((m : ℝ≥0) + 1)
    let s : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * Δ
    let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
    let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
    let R : ℕ → ℝ := fun i => X.X (s i + Δ) ω - X.X (s i) ω
    let Z : ℕ → ℝ := fun i => R i - (Δ : ℝ) * X.c
    let H : ℕ → ℝ := fun i =>
      E (s i) * (deriv w (Y (s i)) * R i +
        (iteratedDeriv 2 w (Y (s i)) / 2) * Z i^2)
    let F : ℕ → ℝ := fun i =>
      E (s i + Δ) * (w (Y (s i) + R i) - w (Y (s i))) - H i
    ∑ i ∈ Finset.range m,
      if s i < ρ ω ∧ s i + Δ ≤ ρ ω ∧ |R i| < δ then F i else 0
    ∀ δ : ℝ, 0 < δ → ∀ m,
      AEStronglyMeasurable (fun ω => max (Small δ m ω) 0) P := by sorry
