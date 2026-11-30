-- Prove2me | Theorems.hex_14.hex_b0.Thm_AvramDividend_Classical_avram_wave5_03b_actual_finite_horizon_full_negative_C2_generator_signed_drift_L1_energy
-- name    : AvramDividend.Classical.avram_wave5_03b_actual_finite_horizon_full_negative_C2_generator_signed_drift_L1_energy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T11:08:54.637344+00:00
-- url     : https://prove2.me/theorems/14b0f678-d6e5-4d5d-98cf-9dad64e2f5c5
-- title:
--   Finite original-P first absolute moment of signed stopped Lévy generator jump drift
-- statement:
--   For original spectrally negative Lévy X and adapted dividend control D with compact interior C² test w, the signed full-negative source jump drift expressed in actual SpectrallyNegativeLevy.generatorIntegrand form at the stopped prepayment reserve has finite expected absolute norm under literal bounded physical time times original P. This relies on the canonically Proved exact generator-remainder ν-integral equality and original full negative absolute L1 kernel energy, not any unproved source rectangle law.
-- source:
--   Proved 5e3be45e actual generator signed ν integral equality, Proved d451fcea source original-P full negative L1 intensity energy, pinned Mathlib `enorm_integral_le_lintegral_enorm` and `Real.enorm_eq_ofReal_abs`.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_d4.hex_51.Thm_AvramDividend_Classical_avram_wave5_03b_actual_finite_horizon_full_negative_C2_source_physical_L1_L2_energy
import Theorems.hex_5e.hex_3b.Thm_AvramDividend_Classical_avram_wave5_03b_actual_ruin_stopped_source_generator_jump_drift_integral_eq

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_wave5_03b_actual_finite_horizon_full_negative_C2_generator_signed_drift_L1_energy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (C u v δ : ℝ)
    (hw : ContDiffOn ℝ 2 w (Ioo 0 C))
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hu : 0 < u) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (huv : u + δ < v) (hv : v < C)
    (T : ℝ≥0) :
    let Y : ℝ≥0 × Ω → ℝ := fun p => Function.leftLim
      (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1
    let JG : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
      (if (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 then (1 : ℝ) else 0) *
      (if Y p.1 ∈ Icc (u + δ) v then
        SpectrallyNegativeLevy.generatorIntegrand w (Y p.1) p.2 else 0)
    (∫⁻ p : ℝ≥0 × Ω,
      ‖∫ z in Iio (0 : ℝ), JG (p,z) ∂X.ν‖ₑ ∂
      (((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal).prod P) < ⊤ := by sorry
