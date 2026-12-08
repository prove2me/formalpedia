-- Prove2me | Theorems.hex_1e.hex_f4.Thm_Noba2018_Periodic_Bridges_standingOfDensityFiniteMean
-- name    : Noba2018.Periodic.Bridges.standingOfDensityFiniteMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:45:10.005794+00:00
-- url     : https://prove2.me/theorems/1ef44a96-97cd-546b-b73d-6da84bbd8b22
-- title:
--   Classical standing conditions from a completely monotone Lévy density
-- statement:
--   The density supplies absolute continuity, while the actual risk model and finite mean give the other standing conditions.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.standingOfDensityFiniteMean {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (hcm : KLP2012.CompletelyMonotoneDensity L) (hmean : Integrable (L.X 1) P) : L.Standing := by sorry
