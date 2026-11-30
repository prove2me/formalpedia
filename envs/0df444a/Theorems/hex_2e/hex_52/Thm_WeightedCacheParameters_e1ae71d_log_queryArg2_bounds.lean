-- Prove2me | Theorems.hex_2e.hex_52.Thm_WeightedCacheParameters_e1ae71d_log_queryArg2_bounds
-- name    : WeightedCacheParameters_e1ae71d.log_queryArg2_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T10:05:28.72232+00:00
-- url     : https://prove2.me/theorems/2e5275cc-be45-4d79-8f4f-14006d380324
-- title:
--   log_queryArg2_bounds
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Parameters.lean#L355-L361
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Parameters.lean#L355-L361

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_1f.hex_ac.Def_Submission_Weighted_Parameters_w3sum_e1ae71d
set_option autoImplicit false
noncomputable section
open WeightedCacheParameters_e1ae71d
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

theorem WeightedCacheParameters_e1ae71d.log_queryArg2_bounds :
    (19387293186940463 / 250000000000000000 : ℝ) ≤ Real.log queryArg2 ∧ Real.log queryArg2 ≤ (15509834549552371 / 200000000000000000 : ℝ) := by sorry
