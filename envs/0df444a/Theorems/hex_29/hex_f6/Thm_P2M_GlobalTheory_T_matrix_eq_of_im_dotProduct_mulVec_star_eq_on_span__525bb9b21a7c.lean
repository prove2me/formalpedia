-- Prove2me | Theorems.hex_29.hex_f6.Thm_P2M_GlobalTheory_T_matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span__525bb9b21a7c
-- name    : P2M_GlobalTheory_T_matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span__525bb9b21a7c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:55.650125+00:00
-- url     : https://prove2.me/theorems/29f6cf88-fb59-597c-bfa5-a8ba0d63625e
-- title:
--   P2 M Global Theory T matrix eq of im dot Product mul Vec star eq on span  525bb9b21a7c: P2 M Global Theory T matrix eq of im dot Product mul Vec star eq on span  525bb9b21a7c
-- statement:
--   The P2 M Global Theory T matrix eq of im dot Product mul Vec star eq on span  525bb9b21a7c construction uses the P2 M Global Theory T matrix eq of im dot Product mul Vec star eq on span  525bb9b21a7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixEqOfImDotProductMulVecStarEqOnSpanStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixEqOfImDotProductMulVecStarEqOnSpanStatement.lean#L6-L9

import Mathlib
import Definitions.hex_81.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqOfImDotProductMulVecStarEqOnSpan
import Mathlib
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqOfImDotProductMulVecStarEqOnSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span__525bb9b21a7c : ∀ (g : ℕ) (H H' : Matrix (Fin g) (Fin g) ℂ) (S : Set (Fin g → ℂ)),
    Submodule.span ℝ S = ⊤ →
    (∀ a ∈ S, ∀ b ∈ S, (a ⬝ᵥ H.mulVec (star b)).im = (a ⬝ᵥ H'.mulVec (star b)).im) → H = H' := by sorry

alias «GlobalTheory».«T».«matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span'» := P2M_GlobalTheory_T_matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span__525bb9b21a7c
