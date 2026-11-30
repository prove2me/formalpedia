-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_eligible_cell_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:16:00.923807+00:00
-- url     : https://prove2.me/submissions/8c45c2cf-fd6c-4a6c-bd0b-0eeff3042aa2

import Mathlib
import Theorems.hex_23.hex_78.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_cell_set
import Theorems.hex_f9.hex_21.Thm_AvramDividend_Classical_dividendMeasure_Ioc_rightLimit
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_39.hex_bf.Thm_AvramDividend_Classical_avram_locmoll_band_open_cell_mass
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (a b θ : ℝ≥0) (hab : a < b) (hbθ : b ≤ θ)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))
    (μ (Ioc (a : ℝ) (b : ℝ))).toReal =
      (if (b : ℝ≥0∞) < ruinTime X x D ω then rightLimit D b ω else D b ω) -
        rightLimit D a ω := by 
  dsimp only
  rw [Measure.restrict_apply measurableSet_Ioc,
    avram_locmoll_band_eligible_cell_set X x D ω a b θ hab hbθ hθ]
  by_cases he : (b : ℝ≥0∞) < ruinTime X x D ω
  · rw [if_pos he, if_pos he, dividendMeasure_Ioc_rightLimit D hD ω a b]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr
      (avram_wave3_03_dividendStrategy_rightLimit_monotone D hD ω hab.le))
  · rw [if_neg he, if_neg he]
    exact avram_locmoll_band_open_cell_mass D hD ω a b hab
