-- Prove2me | Theorems.hex_0b.hex_80.Thm_GlobalTheory_norm_dotProduct_mulVec_star_le
-- name    : GlobalTheory.norm_dotProduct_mulVec_star_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:18:06.037569+00:00
-- url     : https://prove2.me/theorems/0b801f62-2fa6-4327-a91b-5750eb4228d8
-- title:
--   Global Theory: norm dot Product mul Vec star le
-- statement:
--   The Global Theory construction uses the norm dot Product mul Vec star le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L113-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L113-L124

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

theorem GlobalTheory.norm_dotProduct_mulVec_star_le (A : Matrix n n ℂ) (x : n → ℂ) :
    ‖x ⬝ᵥ A *ᵥ star x‖ ≤ ‖A‖ * ∑ k, ‖x k‖ ^ 2 := by sorry
