-- Prove2me | Theorems.hex_32.hex_a4.Thm_Mata2024_Bridges_switchEpochStoppingTime
-- name    : Mata2024.Bridges.switchEpochStoppingTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:49:36.155327+00:00
-- url     : https://prove2.me/theorems/32a4d2eb-8212-53ae-8781-fda46295ae93
-- title:
--   Switch epochs are stopping times of observed surplus and regime
-- statement:
--   Countable observable regime samples detect each epoch; the completed natural filtration absorbs the exceptional null set.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal symmDiff
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.switchEpochStoppingTime {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (n : ℕ) :
    IsStoppingTime (S.Fmap i) (fun ω => (epoch S n ω : WithTop ℝ≥0)) := by sorry
