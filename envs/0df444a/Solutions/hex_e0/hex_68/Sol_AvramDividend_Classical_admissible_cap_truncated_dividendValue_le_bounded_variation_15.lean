-- Prove2me | solution 15 for AvramDividend.Classical.admissible_cap_truncated_dividendValue_le_bounded_variation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T14:37:33.620946+00:00
-- url     : https://prove2.me/submissions/f797f251-054a-4a31-8942-ac58f0d57d7d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_d3.hex_07.Thm_AvramDividend_Classical_local_verification_stochastic_core_side_conditions
import Theorems.hex_65.hex_b5.Thm_AvramDividend_Classical_admissible_cap_truncated_zero_horizon_hjb_bound
import Theorems.hex_23.hex_dd.Thm_AvramDividend_Classical_avram_wave3_03_bv_complete_closed_horizon_sharp_expected_drift_budget
import Theorems.hex_3a.hex_e3.Thm_AvramDividend_Classical_avram_wave7_04_original_BV_complement_real_stieltjes_HJB_budget
import Theorems.hex_07.hex_1f.Thm_AvramDividend_Classical_avram_wave7_03_original_real_toReal_cash_mean_eq_signed_stieltjes_mean
import Theorems.hex_79.hex_97.Thm_AvramDividend_Classical_avram_wave7_03_original_signed_stieltjes_budget_to_ennreal_cash

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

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
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x) := by
  have hsmooth :
      (¬ X.BoundedVariation →
        ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
      (X.BoundedVariation →
        ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) := by
    constructor
    · intro hnot
      exact False.elim (hnot hBV)
    · intro _
      exact hw_smooth
  obtain ⟨hgen, hgrad, hnonneg, hjump⟩ :=
    local_verification_stochastic_core_side_conditions
      X q w C hw_cont hw0 hsmooth hw_hjb x hxc D hD
  classical
  by_cases hTzero : T = 0
  · rw [hTzero]
    exact admissible_cap_truncated_zero_horizon_hjb_bound
      X q x w C hw_cont hw0 hsmooth hw_hjb D hD hxc
  · by_cases hEnvelope : x + T * X.drift ≤ w x
    · let S : ℝ≥0 := ⟨T, hT⟩
      have hRaw :=
        avram_wave3_03_bv_complete_closed_horizon_sharp_expected_drift_budget
          X hX hBV x hx C hxc D hD q (le_of_lt hq) S
      have hCoe : (S : ℝ) = T := rfl
      rw [hCoe] at hRaw
      exact hRaw.trans (ENNReal.ofReal_le_ofReal hEnvelope)
    · have hReal :
          (∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
            ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal ∂P) ≤
            w x :=
        avram_wave7_04_original_BV_complement_real_stieltjes_HJB_budget
          X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
          hgen hgrad x hx hxc D hD hnonneg hjump T hT hEnvelope
      have hMeanEq :
          (∫ ω, (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
            ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal ∂P) =
          (∫ ω, ∫ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
            Real.exp (-(q * t)) ∂(dividendMeasure D ω) ∂P) :=
        avram_wave7_03_original_real_toReal_cash_mean_eq_signed_stieltjes_mean
          X x C D hD q (le_of_lt hq) T hT
      have hSigned :
          (∫ ω, ∫ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
            Real.exp (-(q * t)) ∂(dividendMeasure D ω) ∂P) ≤ w x := by
        rw [← hMeanEq]
        exact hReal
      exact avram_wave7_03_original_signed_stieltjes_budget_to_ennreal_cash
        X x C D hD q (le_of_lt hq) T hT (w x) hSigned
