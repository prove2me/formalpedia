-- Prove2me | Theorems.hex_05.hex_68.Thm_GlobalTheory_GL_upperTriangular_eq_diagonal_mul_unitriangular
-- name    : GlobalTheory.GL_upperTriangular_eq_diagonal_mul_unitriangular
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:01:23.43013+00:00
-- url     : https://prove2.me/theorems/05689dfe-6d85-4228-b3cf-f4c7fe3ff80c
-- title:
--   Global Theory: GL upper Triangular eq diagonal mul unitriangular
-- statement:
--   The Global Theory construction uses the GL upper Triangular eq diagonal mul unitriangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GLUpperTriangularEqDiagonalMulUnitriangular.lean#L7-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GLUpperTriangularEqDiagonalMulUnitriangular.lean#L7-L36

import Mathlib
import Definitions.hex_41.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GLUpperTriangularEqDiagonalMulUnitriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.GL_upperTriangular_eq_diagonal_mul_unitriangular :
    ∀ (n : ℕ) (B : GL (Fin n) ℂ), B.val.BlockTriangular id → ∃ D U : GL (Fin n) ℂ,
      B = D * U ∧ D.val.IsDiag ∧ (∀ i, D.val i i = B.val i i) ∧
      U.val.BlockTriangular id ∧ ∀ i, U.val i i = 1 := by sorry
