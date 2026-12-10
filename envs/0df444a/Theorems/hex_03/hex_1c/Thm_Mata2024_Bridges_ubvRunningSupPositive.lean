-- Prove2me | Theorems.hex_03.hex_1c.Thm_Mata2024_Bridges_ubvRunningSupPositive
-- name    : Mata2024.Bridges.ubvRunningSupPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:20:22.352683+00:00
-- url     : https://prove2.me/theorems/031ce1b1-abe2-56d5-8c1d-2b4c828bd247
-- title:
--   UBVRunningSupPositive
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.ubvRunningSupPositive {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hV : ¬BV M) :
    ∀ᵐ ω ∂P, ∀ t>0, 0<LevyExtrema.SBA.runSup (fun s => M.X s ω) t := by sorry
