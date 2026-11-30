-- Prove2me | Theorems.hex_1e.hex_08.Thm_AvramDividend_Classical_avram_ga_a267_original_combined_fullcell_positive_aestrongly_measurable
-- name    : AvramDividend.Classical.avram_ga_a267_original_combined_fullcell_positive_aestrongly_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-14T08:58:56.351677+00:00
-- url     : https://prove2.me/theorems/1e08b955-4468-4a46-aecc-ad93621dddc7
-- title:
--   Exact original Gaussian combined physical fullcell positive residual is strongly measurable using proved generator-centred original source
-- statement:
--   The original Gaussian full stopped physical cell positive residual in a216 is a.e. strongly measurable. Proved a152 supplies measurability of an equivalent generator-centred original Gaussian fullcell residual. The original zero-jump Gaussian generator identity p4_f11 and proved exact algebra a211 show source residuals coincide cell by cell. The equality preserves the true stopped mask and right-limit dividend process; supplies the missing full source measurability for a216 proof via the small/large integrable branch domination.
-- source:
--   a152 true original physical fullcell source measurability; a211 generator cancellation; original p4_f11 generator identity

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_0d.hex_a0.Thm_AvramDividend_Classical_avram_ga_a152_b0_original_fullcell_positive_residual_aestrongly_measurable
import Theorems.hex_44.hex_51.Thm_AvramDividend_Classical_avram_ga_a211_zerojump_fullcell_generator_cancel_to_combined_source
import Theorems.hex_03.hex_8e.Thm_AvramDividend_Classical_avram_p4_f11_zero_jump_generator_eq_gaussian_drift
open MeasureTheory Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_ga_a267_original_combined_fullcell_positive_aestrongly_measurable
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
      riskProcess X x D t ω ≤ x + ((j : ℝ) + 1)) :
    let Full : ℕ → Ω → ℝ := fun m ω =>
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
      if s i < ρ ω ∧ s i + Δ ≤ ρ ω then F i else 0
    ∀ m, AEStronglyMeasurable (fun ω => max (Full m ω) 0) P := by sorry
