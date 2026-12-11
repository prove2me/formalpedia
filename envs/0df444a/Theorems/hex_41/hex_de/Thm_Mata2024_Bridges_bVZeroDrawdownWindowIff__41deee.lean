-- Prove2me | Theorems.hex_41.hex_de.Thm_Mata2024_Bridges_bVZeroDrawdownWindowIff__41deee
-- name    : Mata2024.Bridges.bVZeroDrawdownWindowIff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:42:17.305474+00:00
-- url     : https://prove2.me/theorems/41deee25-e516-5d70-ae55-ab7edd3aee9f
-- title:
--   BV Zero Drawdown Window Iff
-- statement:
--   BV Zero Drawdown Window Iff. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.bVZeroDrawdownWindowIff (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0=0)
    (b : ℝ) (hb : 0 ≤ b) (T : ℝ≥0)
    (hSum : ∀ t : ℝ≥0,Summable (fun s : Ioc (0:ℝ≥0) t => |X s-leftLim X s|))
    (hSplit : ∀ t : ℝ≥0, X t = b*(t:ℝ)+∑' s : Ioc (0:ℝ≥0) t,(X s-leftLim X s)) :
    (∀ t ∈ Ioc (0:ℝ≥0) T, leftLim X t ≤ X t) ↔
      ∀ t ≤ T, LevyExtrema.SBA.runSup X t = X t := by sorry
