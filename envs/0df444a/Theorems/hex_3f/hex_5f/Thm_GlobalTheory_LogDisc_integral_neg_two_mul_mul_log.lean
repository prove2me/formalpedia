-- Prove2me | Theorems.hex_3f.hex_5f.Thm_GlobalTheory_LogDisc_integral_neg_two_mul_mul_log
-- name    : GlobalTheory.LogDisc.integral_neg_two_mul_mul_log
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:44:05.24338+00:00
-- url     : https://prove2.me/theorems/3f5ffba1-d797-4c5a-8a49-5b6aaff58af5
-- title:
--   Log Disc: integral neg two mul mul log
-- statement:
--   The Log Disc construction uses the integral neg two mul mul log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularityBallIntegralBound.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularityBallIntegralBound.lean#L9-L29

import Mathlib
import Definitions.hex_96.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularityBallIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.LogDisc
open Real Set
open scoped ENNReal

theorem GlobalTheory.LogDisc.integral_neg_two_mul_mul_log {R : ℝ} (hR : 0 ≤ R) :
    ∫ s in (0:ℝ)..R, -2 * (s * Real.log s) = R ^ 2 / 2 - R ^ 2 * Real.log R := by sorry
