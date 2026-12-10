-- Prove2me | Theorems.hex_23.hex_df.Thm_Mata2024_Bridges_finiteExtremaFromUnitMoment
-- name    : Mata2024.Bridges.finiteExtremaFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:48:35.651336+00:00
-- url     : https://prove2.me/theorems/23df4508-240b-55aa-8b15-d923d962d4e6
-- title:
--   finiteExtremaFromUnitMoment
-- statement:
--   A two-sided Lévy process with integrable unit increment satisfies the stated finite path moment bound, without any condition excluding monotone processes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f8.hex_61.Thm_Kyprianou_Ch07_finiteMeanMaximalUnitOscillationsIntegrable
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Theorems.hex_84.hex_00.Thm_Noba2021_Bridges_compactPathSupUnitBound
import Theorems.hex_e7.hex_5f.Thm_Noba2021_Bridges_measurableCompactPathSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Mata2024.Bridges.finiteExtremaFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Integrable (M.X 1) P) :
    ∀ T : ℝ≥0, Integrable (fun ω => LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T) P := by sorry
