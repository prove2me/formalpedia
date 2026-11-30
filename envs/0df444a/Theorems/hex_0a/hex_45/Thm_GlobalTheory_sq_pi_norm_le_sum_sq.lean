-- Prove2me | Theorems.hex_0a.hex_45.Thm_GlobalTheory_sq_pi_norm_le_sum_sq
-- name    : GlobalTheory.sq_pi_norm_le_sum_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:59.285164+00:00
-- url     : https://prove2.me/theorems/0a457d4e-2017-4acd-917e-875767095d4b
-- title:
--   Global Theory: sq pi norm le sum sq
-- statement:
--   The Global Theory construction uses the sq pi norm le sum sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBoundedGradientOnHalfBall.lean#L6-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothBoundedGradientOnHalfBall.lean#L6-L15

import Mathlib
import Definitions.hex_a6.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.sq_pi_norm_le_sum_sq {e : ℕ} (w : Fin e → ℂ) : ‖w‖ ^ 2 ≤ ∑ k, ‖w k‖ ^ 2 := by sorry
