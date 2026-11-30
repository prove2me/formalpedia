-- Prove2me | Theorems.hex_12.hex_a3.Thm_GlobalTheory_card_eigenvalues_sign_add
-- name    : GlobalTheory.card_eigenvalues_sign_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:14:00.907714+00:00
-- url     : https://prove2.me/theorems/12a36001-3e95-4edd-b4d5-4ea4cca4261f
-- title:
--   Global Theory: card eigenvalues sign add
-- statement:
--   The Global Theory construction uses the card eigenvalues sign add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L351-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L351-L386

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

theorem GlobalTheory.card_eigenvalues_sign_add {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {E : Matrix n n ℂ} (hE : ‖E‖ < 1) (hH : (diagonal j + E).IsHermitian) :
    (Finset.univ.filter fun k => 0 < hH.eigenvalues k).card =
        (Finset.univ.filter fun k => j k = 1).card ∧
      (Finset.univ.filter fun k => hH.eigenvalues k < 0).card =
        (Finset.univ.filter fun k => j k = -1).card := by sorry
