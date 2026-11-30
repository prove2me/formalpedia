-- Prove2me | solution 16 for AvramDividend.Classical.admissible_cap_dividendValue_le_bounded_variation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T12:35:19.081002+00:00
-- url     : https://prove2.me/submissions/9c46e015-2599-4f90-a697-f20d8c436dda
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_1f.hex_ba.Thm_AvramDividend_Classical_avram_p3_g2_original_zero_or_strict_preruin_C1_canonical_hjump_without_standing
import Theorems.hex_62.hex_18.Thm_AvramDividend_Classical_avram_p3_g2_original_strict_preruin_closed_cap_C1_lower_envelope
import Theorems.hex_15.hex_c0.Thm_AvramDividend_Classical_capped_riskProcess_range_before_ruin_including_zero
import Theorems.hex_c5.hex_c9.Thm_AvramDividend_Classical_avram_p3_bv_initial_value_nonnegative
import Theorems.hex_c1.hex_e2.Thm_AvramDividend_Classical_avram_p3_bv_original_source_signed_fatou_grid_certificate
import Theorems.hex_e8.hex_25.Thm_AvramDividend_Classical_avram_p3_bv_signed_full_from_Fatou_mesh
import Theorems.hex_6b.hex_d2.Thm_AvramDividend_Classical_avram_limit2_bv_hjb_signed_terminal_to_perpetual

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

/-- Original capped BV value from a nonnegative signed-Fatou source grid. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) :
    dividendValue X q x D ≤ ENNReal.ofReal (w x) := by
  have hGrad : ∀ y : ℝ, 0 < y →
      ENNReal.ofReal y < C → 1 ≤ deriv w y := by
    intro y hy hyC
    have hs : (1 : ℝ) - deriv w y ≤ 0 := by
      calc
        1 - deriv w y ≤
            max (X.generator w y - q * w y) (1 - deriv w y) :=
          le_max_right _ _
        _ = 0 := (hw_hjb y hy hyC).2
    linarith
  have hGen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0 := by
    intro y hy hyC
    rcases hw_hjb y hy hyC with ⟨hi, hm⟩
    exact ⟨hi, (le_max_left _ _).trans_eq hm⟩
  have hJump :=
    avram_p3_g2_original_zero_or_strict_preruin_C1_canonical_hjump_without_standing
      X C hC w hw_cont hw_smooth hGrad x hxc D hD
  have hNonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω) := by
    intro ω t ht hBefore
    have hLower :=
      avram_p3_g2_original_strict_preruin_closed_cap_C1_lower_envelope
        X C hC w hw_cont hw_smooth hGrad x D hD ω t ht hBefore
    have hRange := capped_riskProcess_range_before_ruin_including_zero
      X x hx C hxc D hD ω t hBefore
    linarith only [hLower, hRange.1, hw0]
  have hwx : 0 ≤ w x :=
    avram_p3_bv_initial_value_nonnegative C hC w hw_cont hw0
      hw_smooth hGrad x hx hxc
  have hBudget : ∀ (T : ℝ) (hT : 0 ≤ T), 0 < T →
      let S : ℝ≥0 := ⟨T, hT⟩
      let Term : Ω → ℝ := fun ω =>
        if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (x + X.X S ω - rightLimit D S ω)
        else 0
      (∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
        ENNReal.ofReal (Real.exp (-(q * t)))
          ∂(dividendMeasure D ω)).toReal ∂P) +
      (∫ ω, Term ω ∂P) ≤ w x := by
    intro T hT hTpos
    obtain ⟨F, M, B, hFmeas, hFint, hFnonneg, hSigned, hMesh,
      hLiminf⟩ := avram_p3_bv_original_source_signed_fatou_grid_certificate
        X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
        hGen hGrad x hx hxc D hD hNonneg hJump T hT hTpos
    exact avram_p3_bv_signed_full_from_Fatou_mesh
      X hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hGrad
      x hwx D hD hNonneg hJump T hT hTpos
      F M B hFmeas hFint hFnonneg hSigned hMesh hLiminf
  exact (avram_limit2_bv_hjb_signed_terminal_to_perpetual
    X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
    hw_hjb x hx hxc D hD hBudget).2
