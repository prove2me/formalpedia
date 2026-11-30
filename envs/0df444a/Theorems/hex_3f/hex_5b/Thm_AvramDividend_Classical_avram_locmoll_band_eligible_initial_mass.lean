-- Prove2me | Theorems.hex_3f.hex_5b.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_initial_mass
-- name    : AvramDividend.Classical.avram_locmoll_band_eligible_initial_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:37:37.413353+00:00
-- url     : https://prove2.me/theorems/3f5bce80-15f9-449e-ab7b-487f22ca82a4
-- title:
--   The initial atom of the eligible measure is the original right dividend at zero
-- statement:
--   The initial atom of the eligible measure is the original right dividend at zero
-- source:
--   Exact physical dividend grid ledger b1fb1ecb-b85a-5b16-a96e-a6d7836b45a4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_eligible_initial_mass
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (H : ℝ≥0) :
    (((dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ))) {0}).toReal =
      rightLimit D 0 ω := by sorry
