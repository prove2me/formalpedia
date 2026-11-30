-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave7_17_original_BV_complement_expected_drift_jump_cover_one_L1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T20:27:45.974979+00:00
-- url     : https://prove2.me/submissions/a573daa5-d113-4b80-a1a0-31b0e06f5579

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_f2.hex_ef.Thm_AvramDividend_Classical_avram_wave7_17_original_BV_ruin_stopped_strict_interior_measurable
import Theorems.hex_7b.hex_de.Thm_AvramDividend_Classical_avram_wave7_17_original_BV_complement_automatic_stopped_drift_L1_and_HJB_residual_zero
import Theorems.hex_b4.hex_a4.Thm_AvramDividend_Classical_avram_wave7_17_original_BV_complement_stopped_interior_expected_jump_drift_cover
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
noncomputable section

/-- The exact stopped expected positive physical drift is covered by the
source killing-minus-negative-jump generator under its one-sided L¹ condition. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (H : ℝ) (hH : 0 ≤ H)
    (hEnvelope : ¬ (x + H * X.drift ≤ w x))
    (T : ℝ≥0) :
    let μ : Measure (ℝ≥0 × Ω) :=
      ((((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal).prod P)
    let Y : ℝ≥0 × Ω → ℝ := fun p =>
      Function.leftLim (fun t : ℝ≥0 =>
        x + X.X t p.2 - rightLimit D t p.2) p.1
    let S : Set (ℝ≥0 × Ω) :=
      {p | p.1 ≤ T ∧ (p.1 : ℝ≥0∞) < ruinTime X x D p.2 ∧
        0 < Y p ∧ ENNReal.ofReal (Y p) < C}
    IntegrableOn
      (fun p => Real.exp (-(q * (p.1 : ℝ))) *
        (q * w (Y p) - (∫ z in Iio (0 : ℝ),
          w (Y p + z) - w (Y p) ∂X.ν))) S μ →
    (∫ p in S, Real.exp (-(q * (p.1 : ℝ))) * X.drift ∂μ) ≤
    (∫ p in S, Real.exp (-(q * (p.1 : ℝ))) *
      (q * w (Y p) - (∫ z in Iio (0 : ℝ),
        w (Y p + z) - w (Y p) ∂X.ν)) ∂μ) := by
  dsimp only
  intro hRight
  have hS : MeasurableSet
      {p : ℝ≥0 × Ω |
        p.1 ≤ T ∧ (p.1 : ℝ≥0∞) < ruinTime X x D p.2 ∧
        0 < Function.leftLim (fun t : ℝ≥0 =>
          x + X.X t p.2 - rightLimit D t p.2) p.1 ∧
        ENNReal.ofReal (Function.leftLim (fun t : ℝ≥0 =>
          x + X.X t p.2 - rightLimit D t p.2) p.1) < C} :=
    avram_wave7_17_original_BV_ruin_stopped_strict_interior_measurable
      X x D hD.1.1 T C
  have hAuto :=
    avram_wave7_17_original_BV_complement_automatic_stopped_drift_L1_and_HJB_residual_zero
      X hX hBV q hq w C hC hw_cont hw0 hw_smooth hw_gen hw_grad
      x hx hxc D hD H hH hEnvelope T
  exact avram_wave7_17_original_BV_complement_stopped_interior_expected_jump_drift_cover
    X hX hBV q hq w C hC hw_cont hw0 hw_smooth hw_gen hw_grad
    x hx hxc D hD H hH hEnvelope T hS hAuto.1 hRight
