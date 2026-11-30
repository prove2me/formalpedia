-- Prove2me | Theorems.hex_1f.hex_9c.Thm_GlobalTheory_norm_diag_le_l2_opNorm
-- name    : GlobalTheory.norm_diag_le_l2_opNorm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:01.575348+00:00
-- url     : https://prove2.me/theorems/1f9c124c-c33f-4e95-b1b7-ea1b95c34c42
-- title:
--   Global Theory: norm diag le l2 op Norm
-- statement:
--   The Global Theory construction uses the norm diag le l2 op Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L126-L131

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
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.norm_diag_le_l2_opNorm (A : Matrix n n ℂ) (k : n) : ‖A k k‖ ≤ ‖A‖ := by sorry
