-- Prove2me | Theorems.hex_1b.hex_f3.Thm_Noba2021_Bridges_lowerReflectedUpperStopping
-- name    : Noba2021.Bridges.lowerReflectedUpperStopping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:10:17.460113+00:00
-- url     : https://prove2.me/theorems/1bf3d3bf-ec3d-5828-b6ac-1f09d9461676
-- title:
--   The first upper passage of the lower-reflected process is a stopping time
-- statement:
--   Use the adapted running infimum and the completed-filtration càdlàg modification.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_01.hex_03.Thm_Noba2021_Bridges_adaptedRunningSupFromCadlag
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_1f.hex_02.Thm_Noba2021_Bridges_stoppingTimeCongrCompleted
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.lowerReflectedUpperStopping {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) : IsStoppingTime F (firstAbove (lower M x) a) := by sorry
