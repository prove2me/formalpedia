-- Prove2me | Theorems.hex_25.hex_bf.Thm_GlobalTheory_submatrix_eq_diagonal_add
-- name    : GlobalTheory.submatrix_eq_diagonal_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:17:59.419363+00:00
-- url     : https://prove2.me/theorems/25bff3bd-da73-485c-a3b3-485b44ec6b46
-- title:
--   Global Theory: submatrix eq diagonal add
-- statement:
--   The Global Theory construction uses the submatrix eq diagonal add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L514-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L514-L518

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
open NormedSpace
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [Fintype m] [Fintype n]

theorem GlobalTheory.submatrix_eq_diagonal_add (j : n → ℂ) (G : Matrix n n ℂ) {e : m → n}
    (he : Function.Injective e) :
    G.submatrix e e = diagonal (j ∘ e) + (G - diagonal j).submatrix e e := by sorry
