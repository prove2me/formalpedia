-- Prove2me | Theorems.hex_3a.hex_5f.Thm_GlobalTheory_matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span
-- name    : GlobalTheory.matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:33:52.743898+00:00
-- url     : https://prove2.me/theorems/3a5f913d-463c-4d82-a6f6-58d10add2edf
-- title:
--   Global Theory: matrix eq of im dot Product mul Vec star eq on span
-- statement:
--   The Global Theory construction uses the matrix eq of im dot Product mul Vec star eq on span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixEqOfImDotProductMulVecStarEqOnSpan.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixEqOfImDotProductMulVecStarEqOnSpan.lean#L6-L42

import Mathlib
import Definitions.hex_81.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqOfImDotProductMulVecStarEqOnSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span :
    ∀ (g : ℕ) (H H' : Matrix (Fin g) (Fin g) ℂ) (S : Set (Fin g → ℂ)),
    Submodule.span ℝ S = ⊤ →
    (∀ a ∈ S, ∀ b ∈ S, (a ⬝ᵥ H.mulVec (star b)).im = (a ⬝ᵥ H'.mulVec (star b)).im) → H = H' := by sorry
