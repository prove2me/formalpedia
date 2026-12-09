-- Prove2me | Theorems.hex_0c.hex_33.Thm_Noba2021_Bridges_strictExitRestartAtPossibleOvershoot
-- name    : Noba2021.Bridges.strictExitRestartAtPossibleOvershoot
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:40:05.545061+00:00
-- url     : https://prove2.me/theorems/0c333dad-5457-5980-aed2-601c74efb5f6
-- title:
--   Strict passage restarts correctly at a possible overshoot
-- statement:
--   If no strict exit occurs before the cut, the original clock is the cut plus the restarted clock, including immediate exit when the cut overshoots.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_db.hex_74.Thm_Noba2021_Bridges_strictPassageShiftAfterDelay
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.strictExitRestartAtPossibleOvershoot (Y : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ)
    (hR : ContinuousWithinAt Y (Ici s) s)
    (hPre : ∀ t : ℝ≥0, 0<t → t<s → Y t≤a) :
    firstAbove (fun t (_ : Unit) => Y t) a () =
      (s : WithTop ℝ≥0) + firstAbove (fun t (_ : Unit) => Y (s+t)) a () := by sorry
