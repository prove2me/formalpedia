-- Prove2me | Theorems.hex_0e.hex_5a.Thm_Noba2021_Bridges_upperReflectedExitAtFirstContact
-- name    : Noba2021.Bridges.upperReflectedExitAtFirstContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:41:37.13135+00:00
-- url     : https://prove2.me/theorems/0e5a5a69-d727-5908-a91a-9b11a5723e1f
-- title:
--   Exact decomposition of the upper-reflected lower exit
-- statement:
--   Before upper contact use the unreflected path; at upper contact restart from a new record.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_eb.hex_41.Thm_Noba2021_Bridges_runningSupRestartAtRecord
import Theorems.hex_db.hex_74.Thm_Noba2021_Bridges_strictPassageShiftAfterDelay
import Theorems.hex_11.hex_61.Thm_Noba2021_Bridges_passageAgreesBeforeCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.upperReflectedExitAtFirstContact (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (a x : ℝ) (ha : 0 < a) (hx : x ∈ Icc 0 a) :
    let U := firstAbove (fun t (_ : Unit) => x+X t) a ()
    let D := firstBelow (fun t (_ : Unit) => x+X t) 0 ()
    let H : ℝ≥0∞ := firstAbove (fun t (_ : Unit) =>
      max (a-x) (LevyExtrema.SBA.runSup X t)-X t) a ()
    (¬ U < D → H = D) ∧
    (∀ s : ℝ≥0, U = (s:WithTop ℝ≥0) → U < D →
      let Y (u : ℝ≥0) := X (s+u)-X s
      let V : ℝ≥0∞ := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup Y t-Y t) a ()
      H = (s:ℝ≥0∞) + V) := by sorry
