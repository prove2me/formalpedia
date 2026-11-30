-- Prove2me | Theorems.hex_44.hex_08.Thm_GlobalTheory_posDef_neg_submatrix_diagonal_add
-- name    : GlobalTheory.posDef_neg_submatrix_diagonal_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:17:59.222842+00:00
-- url     : https://prove2.me/theorems/44080076-1a0b-46d9-bcfd-9f09b9457a64
-- title:
--   Global Theory: pos Def neg submatrix diagonal add
-- statement:
--   The Global Theory construction uses the pos Def neg submatrix diagonal add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L270-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L270-L277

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

theorem GlobalTheory.posDef_neg_submatrix_diagonal_add {j : n → ℂ} {E : Matrix n n ℂ} (hE : E.IsHermitian)
    (hE1 : ‖E‖ < 1) {e : m → n} (he : Function.Injective e) (hj : ∀ a, j (e a) = -1) :
    (-(diagonal j + E).submatrix e e).PosDef := by sorry
