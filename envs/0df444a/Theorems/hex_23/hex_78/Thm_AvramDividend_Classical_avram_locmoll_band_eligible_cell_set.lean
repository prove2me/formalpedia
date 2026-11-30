-- Prove2me | Theorems.hex_23.hex_78.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_cell_set
-- name    : AvramDividend.Classical.avram_locmoll_band_eligible_cell_set
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:04:44.793393+00:00
-- url     : https://prove2.me/theorems/2378f3e4-d521-4eab-b553-dc2ec38a73ef
-- title:
--   Eligible positive clipped cell equals its full half-open interval or the interval with its ruin endpoint removed
-- statement:
--   Eligible positive clipped cell equals its full half-open interval or the interval with its ruin endpoint removed
-- source:
--   Physical Stieltjes cell construction 26046577-5352-401a-93c1-5e0820265669

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_eligible_cell_set
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (a b θ : ℝ≥0) (hab : a < b) (hbθ : b ≤ θ)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    Ioc (a : ℝ) (b : ℝ) ∩ (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ)) =
      if (b : ℝ≥0∞) < ruinTime X x D ω then Ioc (a : ℝ) (b : ℝ)
      else Ioo (a : ℝ) (b : ℝ) := by sorry
