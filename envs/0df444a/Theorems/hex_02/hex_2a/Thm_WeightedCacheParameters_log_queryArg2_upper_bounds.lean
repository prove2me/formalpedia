-- Prove2me | Theorems.hex_02.hex_2a.Thm_WeightedCacheParameters_log_queryArg2_upper_bounds
-- name    : WeightedCacheParameters.log_queryArg2_upper_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:55:29.446514+00:00
-- url     : https://prove2.me/theorems/022a6961-6e8c-45a5-aa0e-e75050394f8d
-- title:
--   Weighted Cache Parameters: log query Arg2 upper bounds
-- statement:
--   The Weighted Cache Parameters construction uses the log query Arg2 upper bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Parameters.lean#L341-L348
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Parameters.lean#L341-L348

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters
set_option autoImplicit false
noncomputable section
open WeightedCacheParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem WeightedCacheParameters.log_queryArg2_upper_bounds :
    (4841665204370351 / 62500000000000000 : ℝ) ≤ Real.log ((1080546188369868367 / 1000000000000000000 : ℝ)) ∧ Real.log ((1080546188369868367 / 1000000000000000000 : ℝ)) ≤ (38733321634962809 / 500000000000000000 : ℝ) := by sorry
