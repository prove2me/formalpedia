-- Prove2me | Theorems.hex_39.hex_bf.Thm_AvramDividend_Classical_avram_locmoll_band_open_cell_mass
-- name    : AvramDividend.Classical.avram_locmoll_band_open_cell_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:04:46.999425+00:00
-- url     : https://prove2.me/theorems/39bf03d9-38c5-4e53-8232-246fc4a28f5b
-- title:
--   Open positive cell Stieltjes mass equals prepayment minus the earlier right limit
-- statement:
--   Open positive cell Stieltjes mass equals prepayment minus the earlier right limit
-- source:
--   Physical Stieltjes cell construction 26046577-5352-401a-93c1-5e0820265669

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_open_cell_mass
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (a b : ℝ≥0) (hab : a < b) :
    (dividendMeasure D ω (Ioo (a : ℝ) (b : ℝ))).toReal =
      D b ω - rightLimit D a ω := by sorry
