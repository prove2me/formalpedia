-- Prove2me | Theorems.hex_22.hex_a9.Thm_Noba2021_Bridges_restartDrawdownClock
-- name    : Noba2021.Bridges.restartDrawdownClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:09:09.332946+00:00
-- url     : https://prove2.me/theorems/22a98e83-8676-5963-825d-6faa1bfdae0f
-- title:
--   Chronological drawdown clock equals anchor plus future drawdown clock
-- statement:
--   A zero prefix does not contribute to the restarted running extremum or to the strict passage.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_eb.hex_41.Thm_Noba2021_Bridges_runningSupRestartAtRecord
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_db.hex_74.Thm_Noba2021_Bridges_strictPassageShiftAfterDelay
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.restartDrawdownClock (Z Y : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    (hZ : IsCadlag Z) (hBefore : ∀ t ≤ s, Z t = 0)
    (hAfter : ∀ u, Z (s+u) = Y u) :
    let U : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup Z t-Z t) a ()
    let V : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup Y t-Y t) a ()
    U = (s:ℝ≥0∞)+V := by sorry
