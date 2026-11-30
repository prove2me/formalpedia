-- Prove2me | solution 1 for P2M_GlobalTheory_T_GL_upperTriangular_eq_diagonal_mul_unitriangular__a667f8518494
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:16:27.335345+00:00
-- url     : https://prove2.me/submissions/3bab5db3-53fe-4ef7-8f9e-aa9166cd9cd4

import Mathlib
import Definitions.hex_41.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GLUpperTriangularEqDiagonalMulUnitriangular
import Definitions.hex_f9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GLUpperTriangularEqDiagonalMulUnitriangularStatement
import Theorems.hex_05.hex_68.Thm_GlobalTheory_GL_upperTriangular_eq_diagonal_mul_unitriangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (B : GL (Fin n) ℂ), B.val.BlockTriangular id → ∃ D U : GL (Fin n) ℂ, B = D * U ∧ D.val.IsDiag ∧ (∀ i, D.val i i = B.val i i) ∧ U.val.BlockTriangular id ∧ ∀ i, U.val i i = 1 := by
  first | exact @GlobalTheory.GL_upperTriangular_eq_diagonal_mul_unitriangular | exact GlobalTheory.GL_upperTriangular_eq_diagonal_mul_unitriangular | (intros; apply GlobalTheory.GL_upperTriangular_eq_diagonal_mul_unitriangular <;> assumption)
end _root_.GlobalTheory.T
