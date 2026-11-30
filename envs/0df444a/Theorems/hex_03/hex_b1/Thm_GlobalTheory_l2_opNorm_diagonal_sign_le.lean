-- Prove2me | Theorems.hex_03.hex_b1.Thm_GlobalTheory_l2_opNorm_diagonal_sign_le
-- name    : GlobalTheory.l2_opNorm_diagonal_sign_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:12:46.717192+00:00
-- url     : https://prove2.me/theorems/03b10c60-46ba-4bf5-a83d-772cf995e90c
-- title:
--   Global Theory: l2 op Norm diagonal sign le
-- statement:
--   The Global Theory construction uses the l2 op Norm diagonal sign le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L54-L58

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

theorem GlobalTheory.l2_opNorm_diagonal_sign_le {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1) :
    ‖(diagonal j : Matrix n n ℂ)‖ ≤ 1 := by sorry
