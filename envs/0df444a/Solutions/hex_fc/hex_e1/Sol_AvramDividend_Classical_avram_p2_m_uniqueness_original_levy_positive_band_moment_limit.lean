-- Prove2me | solution 1 for AvramDividend.Classical.avram_p2_m_uniqueness_original_levy_positive_band_moment_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-03T22:32:10.452703+00:00
-- url     : https://prove2.me/submissions/f436347d-6232-451d-a149-1863a3b2b3a6

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_f0.hex_2f.Thm_AvramDividend_Classical_avram_p2_m_uniqueness_positive_band_two_limits
import Theorems.hex_bb.hex_13.Thm_AvramDividend_Classical_avram_p2_k_original_normalized_weighted_image_moments_converge
import Theorems.hex_bf.hex_2f.Thm_AvramDividend_Classical_avram_p2_k_original_normalized_weighted_image_kmoment_finite
import Theorems.hex_65.hex_a4.Thm_AvramDividend_Classical_avram_p2_i_moment_original_normalized_image_positive_ae
import Theorems.hex_34.hex_7d.Thm_AvramDividend_Classical_avram_p2_i_moment_original_negative_levy_image_all_moments_finite
import Theorems.hex_65.hex_0b.Thm_AvramDividend_Classical_avram_p2_negative_levy_weighted_exp_image_compact_support

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal

/-- Actual original Lévy weighted negative marks uniquely identify every
positive-band moment limit, including logarithmic inverse tests. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (ρ : Measure ℝ)
    (hne : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)))
    (hunit_ρ : ∀ᵐ z ∂ρ, z ∈ Icc (0 : ℝ) 1)
    (hfinite_ρ : ∀ k,
      (∫⁻ z : ℝ, (ENNReal.ofReal z) ^ k ∂ρ) ≠ ⊤)
    (hmom_ρ : ∀ k, Tendsto (fun h : ℝ =>
      ∫⁻ z : ℝ, (ENNReal.ofReal z) ^ k ∂
        (if 0 < h then (ENNReal.ofReal h)⁻¹ •
          ((P.withDensity (fun ω => ENNReal.ofReal
            ((Real.exp (X.X (Real.toNNReal h) ω) - 1) ^ 4))).map
            (fun ω => Real.exp (X.X (Real.toNNReal h) ω)))
         else (0 : Measure ℝ)))
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (∫⁻ z : ℝ, (ENNReal.ofReal z) ^ k ∂ρ)))
    (g : ℝ → ℝ) (hg : Continuous g)
    (δ : ℝ) (hδ : 0 < δ)
    (hzero_small : ∀ z : ℝ, 0 ≤ z → z ≤ δ → g z = 0)
    (hzero_upper : ∀ z : ℝ, 1 ≤ z → g z = 0) :
    (∫ z : ℝ, g z ∂
      (((X.ν.restrict (Iio (0 : ℝ))).withDensity
        (fun y => ENNReal.ofReal ((Real.exp y - 1) ^ 4))).map Real.exp)) =
      (∫ z : ℝ, g z ∂ρ) := by
  letI : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := hne
  let μh (h : ℝ) : Measure ℝ :=
    if 0 < h then (ENNReal.ofReal h)⁻¹ •
      ((P.withDensity (fun ω => ENNReal.ofReal
        ((Real.exp (X.X (Real.toNNReal h) ω) - 1) ^ 4))).map
        (fun ω => Real.exp (X.X (Real.toNNReal h) ω)))
    else 0
  let η : Measure ℝ :=
    ((X.ν.restrict (Iio (0 : ℝ))).withDensity
      (fun y => ENNReal.ofReal ((Real.exp y - 1) ^ 4))).map Real.exp
  have hp : ∀ h, ∀ᵐ z ∂μh h, 0 < z := by
    intro h
    exact avram_p2_i_moment_original_normalized_image_positive_ae X h
  have hs : ∀ᵐ z ∂η, z ∈ Icc (0 : ℝ) 1 := by
    apply ae_iff.mpr
    exact avram_p2_negative_levy_weighted_exp_image_compact_support X
  have hfi : ∀ h k, (∫⁻ z : ℝ, (ENNReal.ofReal z) ^ k ∂μh h) ≠ ⊤ := by
    intro h k
    by_cases hh : 0 < h
    · have ht := avram_p2_k_original_normalized_weighted_image_kmoment_finite
        X h hh k
      exact ne_of_lt (by simpa only [μh, if_pos hh] using ht)
    · simp [μh, hh]
  have hfη : ∀ k, (∫⁻ z : ℝ, (ENNReal.ofReal z) ^ k ∂η) ≠ ⊤ := by
    intro k
    exact avram_p2_i_moment_original_negative_levy_image_all_moments_finite X k
  have hmη : ∀ k, Tendsto
      (fun h : ℝ => ∫⁻ z : ℝ, (ENNReal.ofReal z) ^ k ∂μh h)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (∫⁻ z : ℝ, (ENNReal.ofReal z) ^ k ∂η)) := by
    intro k
    exact avram_p2_k_original_normalized_weighted_image_moments_converge X k
  change (∫ z : ℝ, g z ∂η) = (∫ z : ℝ, g z ∂ρ)
  exact avram_p2_m_uniqueness_positive_band_two_limits
    (nhdsWithin (0 : ℝ) (Ioi 0)) μh η ρ
    hp hs hunit_ρ hfi hfη hfinite_ρ hmη hmom_ρ
    g hg δ hδ hzero_small hzero_upper
