-- Prove2me | Theorems.hex_17.hex_61.Thm_GlobalTheory_abs_log_norm_multisetProd_sub_le
-- name    : GlobalTheory.abs_log_norm_multisetProd_sub_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:44.076804+00:00
-- url     : https://prove2.me/theorems/1761550e-eb6c-4064-bcb3-0c74d4d7b6a7
-- title:
--   Global Theory: abs log norm multiset Prod sub le
-- statement:
--   The Global Theory construction uses the abs log norm multiset Prod sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L29-L48

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory

theorem GlobalTheory.abs_log_norm_multisetProd_sub_le (s : Multiset ℂ) {t : ℝ} (ht : t < 1)
    (hs : ∀ μ ∈ s, ‖μ - 1‖ ≤ t) :
    s.prod ≠ 0 ∧ |Real.log ‖s.prod‖ - (s.sum - s.card).re| ≤
      s.card * (t ^ 2 / (2 * (1 - t))) := by sorry
