-- Prove2me | solution 2 for AvramDividend.Classical.avram_p3_grid4_allcap_original_indexed_signed_source_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-06T06:43:13.310191+00:00
-- url     : https://prove2.me/submissions/8f97a0ae-ec63-471b-b592-0ac001f87752

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_6d.hex_66.Thm_AvramDividend_Classical_avram_p3_grid3_original_indexed_compact_bands_signed_budget
import Theorems.hex_76.hex_b8.Thm_AvramDividend_Classical_avram_p3_grid4_uncapped_expanding_compact_band
import Theorems.hex_20.hex_4e.Thm_AvramDividend_Classical_avram_p3_grid4_finite_cap_expanding_compact_bands
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Classical
noncomputable section

/-- Indexed original compensated jump and HJB signed source under positive caps. -/
theorem solution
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
    (T : ℝ≥0) (hC : 0 < C) :
    ∃ a b : ℕ → ℝ,
      (∀ n, 0 < a n) ∧
      (∀ n, a n ≤ 2) ∧
      (∀ n, a n ≤ b n) ∧
      (∀ n, Icc (a n / 2) (b n) ⊆
        {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
    ∀ n : ℕ,
    let τ : Ω → ℝ≥0 := fun ω =>
      (min (ruinTime X x D ω) (T : ℝ≥0∞)).toNNReal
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
    let F : (ℝ≥0 × Ω) → ℝ := fun p =>
      if p ∈ E then Real.exp (-(q * (p.1 : ℝ))) *
        (X.drift * deriv w (Function.leftLim
          (fun v : ℝ≥0 => x + X.X v p.2 - rightLimit D v p.2) p.1) +
         (∫ z in Iio (0 : ℝ),
            w (Function.leftLim
              (fun v : ℝ≥0 => x + X.X v p.2 - rightLimit D v p.2) p.1 + z) -
            w (Function.leftLim
              (fun v : ℝ≥0 => x + X.X v p.2 - rightLimit D v p.2) p.1) ∂X.ν) -
         q * w (Function.leftLim
          (fun v : ℝ≥0 => x + X.X v p.2 - rightLimit D v p.2) p.1))
      else 0
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict
        {u : ℝ≥0 | 0 < u ∧
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let M : Ω → ℝ := fun ω =>
      (∫ p, H ((p.1, ω), p.2) ∂(NX ω)) -
      (∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal))
    let B : Ω → ℝ := fun ω =>
      ∫ t, F (t, ω)
        ∂(((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal)
    Integrable (fun ω => M ω + B ω) P ∧
      (∫ ω, M ω + B ω ∂P) ≤ 0 := by
  have hGeom :
      ∃ a b : ℕ → ℝ,
        (∀ n, 0 < a n) ∧ (∀ n, a n ≤ 2) ∧
        (∀ n, a n ≤ b n) ∧
        (∀ n, Icc (a n / 2) (b n) ⊆
          {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) := by
    by_cases hTop : C = ⊤
    · subst C
      let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      let b : ℕ → ℝ := fun n => (n : ℝ) + 2
      refine ⟨a, b, ?_, ?_, ?_, ?_⟩
      · intro n
        exact (AvramDividend.Classical.avram_p3_grid4_uncapped_expanding_compact_band n).1
      · intro n
        exact (AvramDividend.Classical.avram_p3_grid4_uncapped_expanding_compact_band n).2.1
      · intro n
        exact (AvramDividend.Classical.avram_p3_grid4_uncapped_expanding_compact_band n).2.2.1
      · intro n
        exact (AvramDividend.Classical.avram_p3_grid4_uncapped_expanding_compact_band n).2.2.2
    · exact AvramDividend.Classical.avram_p3_grid4_finite_cap_expanding_compact_bands C hC hTop
  obtain ⟨a, b, ha, ha2, hab, hBand⟩ := hGeom
  refine ⟨a, b, ha, ha2, hab, hBand, ?_⟩
  exact AvramDividend.Classical.avram_p3_grid3_original_indexed_compact_bands_signed_budget
    X hBV x C D hD w hw_cont hw_neg hw_smooth q hq hw_gen
    T a b ha ha2 hab hBand
