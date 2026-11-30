-- Prove2me | Theorems.hex_10.hex_27.Thm_GlobalTheory_mul_norm_integral_le_of_mul_norm_le
-- name    : GlobalTheory.mul_norm_integral_le_of_mul_norm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:57:26.41635+00:00
-- url     : https://prove2.me/theorems/1027c8be-bd90-5675-a43a-1d6735bb855f
-- title:
--   Global Theory: mul norm integral le of mul norm le
-- statement:
--   The Global Theory construction uses the mul norm integral le of mul norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzDoubleIntegralExists.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzDoubleIntegralExists.lean#L6-L13

import Mathlib
import Definitions.hex_d0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDoubleIntegralExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.mul_norm_integral_le_of_mul_norm_le {α E : Type} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure α) (f : α → E) (B : α → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hB : Integrable B μ) (h : ∀ k, c * ‖f k‖ ≤ B k) :
    c * ‖∫ k, f k ∂μ‖ ≤ ∫ k, B k ∂μ := by sorry
