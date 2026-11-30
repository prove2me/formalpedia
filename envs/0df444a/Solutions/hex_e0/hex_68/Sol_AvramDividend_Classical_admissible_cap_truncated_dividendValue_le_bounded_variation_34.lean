-- Prove2me | solution 34 for AvramDividend.Classical.admissible_cap_truncated_dividendValue_le_bounded_variation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-06T23:07:41.162357+00:00
-- url     : https://prove2.me/submissions/f31dd3bb-1945-401b-8f57-7aac47036946
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_f5.hex_d1.Thm_AvramDividend_Classical_avram_wave8_04_original_BV_positive_time_complete_stieltjes_supermartingale
import Theorems.hex_bf.hex_5b.Thm_AvramDividend_Classical_avram_wave8_04_positive_horizon_strict_survival_terminal_max_eq_signed
import Theorems.hex_47.hex_3f.Thm_AvramDividend_Classical_avram_bv_env3_original_positive_horizon_signed_HJB_to_closed_cash
import Theorems.hex_ac.hex_71.Thm_AvramDividend_Classical_avram_wave7_09_corrected_positive_cap_bv_parent_zero_horizon_full_stieltjes_bound
import Theorems.hex_1f.hex_ba.Thm_AvramDividend_Classical_avram_p3_g2_original_zero_or_strict_preruin_C1_canonical_hjump_without_standing
import Theorems.hex_81.hex_8f.Thm_AvramDividend_Classical_avram_wave6_08_original_corrected_boundary_hjb_pre_ruin_terminal_nonneg
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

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
      X.GeneratorIntegrable w y ∧ max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x) := by
  have hgen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0 := by
    intro y hy hyC
    obtain ⟨hI, hMax⟩ := hw_hjb y hy hyC
    exact ⟨hI, (max_le_iff.mp (le_of_eq hMax)).1⟩
  have hgrad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y := by
    intro y hy hyC
    have hMax := (hw_hjb y hy hyC).2
    have hLe := (max_le_iff.mp (le_of_eq hMax)).2
    linarith
  have hNonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω) := by
    intro ω t ht0 ht
    exact avram_wave6_08_original_corrected_boundary_hjb_pre_ruin_terminal_nonneg
      X x C hC hxc D hD w hw0 hw_cont hw_smooth hgrad ω t ht
  have hJump :=
    avram_p3_g2_original_zero_or_strict_preruin_C1_canonical_hjump_without_standing
      X C hC w hw_cont hw_smooth hgrad x hxc D hD
  by_cases hzero : T = 0
  · subst T
    exact avram_wave7_09_corrected_positive_cap_bv_parent_zero_horizon_full_stieltjes_bound
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hgen hgrad x hxc D hD hNonneg
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    let S : ℝ≥0 := ⟨T, hT⟩
    have hTermEq : (fun ω =>
        if (S : ℝ≥0∞) < ruinTime X x D ω then
          max 0 (Real.exp (-(q * T)) *
            w (x + X.X S ω - rightLimit D S ω))
        else 0) = (fun ω =>
        if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) *
            w (x + X.X S ω - rightLimit D S ω)
        else 0) := by
      funext ω
      exact avram_wave8_04_positive_horizon_strict_survival_terminal_max_eq_signed
        X q w C hC hw_cont hw0 hw_smooth hgrad x D hD T hT hTpos ω
    have hPositive :=
      avram_wave8_04_original_BV_positive_time_complete_stieltjes_supermartingale
        X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
        hgen hgrad x hx hxc D hD hNonneg hJump T hT hTpos
    have hSigned :
        (∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
          ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal ∂P) +
          (∫ ω, (if (S : ℝ≥0∞) < ruinTime X x D ω then
            Real.exp (-(q * T)) *
              w (x + X.X S ω - rightLimit D S ω)
          else 0) ∂P) ≤ w x := by
      have h := hPositive.2
      dsimp only at h
      rw [hTermEq] at h
      exact h
    exact avram_bv_env3_original_positive_horizon_signed_HJB_to_closed_cash
      X hBV q (le_of_lt hq) w C hC hw_cont hw0 hw_neg hw_smooth
      hgrad x hx hxc D hD T hT hTpos hSigned
