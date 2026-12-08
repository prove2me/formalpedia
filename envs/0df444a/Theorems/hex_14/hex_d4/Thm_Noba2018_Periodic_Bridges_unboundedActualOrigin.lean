-- Prove2me | Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
-- name    : Noba2018.Periodic.Bridges.unboundedActualOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:01:53.424808+00:00
-- url     : https://prove2.me/theorems/14d40d87-a4ff-5097-b42d-60f2c5750626
-- title:
--   Unbounded-variation actual scale vanishes at zero
-- statement:
--   Use the proved Gaussian and infinite-small-jump origin results without imposing a finite mean.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_1f.hex_6c.Thm_AvramDividend_Classical_scaleFunction_zero_origin_infinite_small_jumps
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.unboundedActualOrigin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (h : ¬ L.BoundedVariation) : W 0 = 0 := by sorry
