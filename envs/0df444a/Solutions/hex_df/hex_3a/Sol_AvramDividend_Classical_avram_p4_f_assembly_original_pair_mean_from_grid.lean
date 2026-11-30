-- Prove2me | solution 1 for AvramDividend.Classical.avram_p4_f_assembly_original_pair_mean_from_grid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-04T16:49:22.439062+00:00
-- url     : https://prove2.me/submissions/d24cc947-a227-496e-bbaa-4c886e8ff3ff

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_e5.hex_e6.Thm_AvramDividend_Classical_avram_wave7_06_original_negative_band_marked_times_finite
import Theorems.hex_b0.hex_4c.Thm_AvramDividend_Classical_avram_p4_f_assembly_original_chronological_pair_expectation_from_grid
import Theorems.hex_90.hex_3f.Thm_AvramDividend_Classical_avram_p4_f_assembly_original_grid_pair_count_domination
import Theorems.hex_87.hex_89.Thm_AvramDividend_Classical_avram_p4_f_assembly_original_pair_ennreal_to_real_L1
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

/-- Assemble the physical finite-grid Fatou and real-L¹ bridges with explicit source premises. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (hT : 0 < T) (n : ℕ) :
    let F : Ω → Finset ℝ≥0 := fun ω =>
      (avram_wave7_06_original_negative_band_marked_times_finite X ω T n).toFinset
    let K : Ω → ℝ≥0∞ := fun ω =>
      ((((F ω ×ˢ F ω).filter (fun p : ℝ≥0 × ℝ≥0 => p.1 < p.2)).card : ℕ) : ℝ≥0∞)
    let A : ℕ → Ω → ℝ≥0∞ := fun k ω =>
      ((((F ω ×ˢ F ω).filter (fun p : ℝ≥0 × ℝ≥0 =>
        Nat.ceil ((p.1 : ℝ) * (k : ℝ) / (T : ℝ)) <
          Nat.ceil ((p.2 : ℝ) * (k : ℝ) / (T : ℝ)))).card : ℕ) : ℝ≥0∞)
    let r : ℝ :=
      (((T : ℝ≥0∞) * X.ν (Iic (-(1 / ((n : ℝ) + 1))))).toReal)
    (∀ k, Measurable (A k)) →
    AEMeasurable K P →
    Tendsto (fun k => ∫⁻ ω, A k ω ∂P) atTop (𝓝 (ENNReal.ofReal (r ^ 2 / 2))) →
    Integrable (fun ω =>
      2 * (((F ω ×ˢ F ω).filter (fun p : ℝ≥0 × ℝ≥0 => p.1 < p.2)).card : ℝ)) P ∧
    (∫ ω, 2 * (((F ω ×ˢ F ω).filter
      (fun p : ℝ≥0 × ℝ≥0 => p.1 < p.2)).card : ℝ) ∂P) = r ^ 2 := by
  classical
  dsimp only
  intro hAmeas hKmeas hlimit
  let F : Ω → Finset ℝ≥0 := fun ω =>
    (avram_wave7_06_original_negative_band_marked_times_finite X ω T n).toFinset
  let K : Ω → ℝ≥0∞ := fun ω =>
    ((((F ω ×ˢ F ω).filter (fun p : ℝ≥0 × ℝ≥0 => p.1 < p.2)).card : ℕ) : ℝ≥0∞)
  let A : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ((((F ω ×ˢ F ω).filter (fun p : ℝ≥0 × ℝ≥0 =>
      Nat.ceil ((p.1 : ℝ) * (k : ℝ) / (T : ℝ)) <
        Nat.ceil ((p.2 : ℝ) * (k : ℝ) / (T : ℝ)))).card : ℕ) : ℝ≥0∞)
  let r : ℝ :=
    (((T : ℝ≥0∞) * X.ν (Iic (-(1 / ((n : ℝ) + 1))))).toReal)
  change ∀ k, Measurable (A k) at hAmeas
  change AEMeasurable K P at hKmeas
  change Tendsto (fun k => ∫⁻ ω, A k ω ∂P) atTop
    (𝓝 (ENNReal.ofReal (r ^ 2 / 2))) at hlimit
  have hdom : ∀ k ω, A k ω ≤ K ω := by
    exact avram_p4_f_assembly_original_grid_pair_count_domination X T hT n
  have hKmean : (∫⁻ ω, K ω ∂P) =
      ENNReal.ofReal (r ^ 2 / 2) := by
    exact avram_p4_f_assembly_original_chronological_pair_expectation_from_grid
      X T hT n (ENNReal.ofReal (r ^ 2 / 2)) hAmeas hdom hlimit
  have hL1 := avram_p4_f_assembly_original_pair_ennreal_to_real_L1
    X T n hKmeas hKmean
  simpa only [K, ENNReal.toReal_natCast] using hL1
