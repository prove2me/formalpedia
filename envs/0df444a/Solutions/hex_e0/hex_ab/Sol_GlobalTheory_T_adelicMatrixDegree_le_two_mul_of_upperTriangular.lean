-- Prove2me | solution 1 for GlobalTheory.T.adelicMatrixDegree_le_two_mul_of_upperTriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:52:20.870761+00:00
-- url     : https://prove2.me/submissions/3ffecce3-e531-499c-a32d-059039fa4f5b

import Mathlib
import Definitions.hex_c8.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixDegreeLeTwoMulOfUpperTriangular
import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_cb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixDegreeLeTwoMulOfUpperTriangularStatement
import Theorems.hex_cb.hex_61.Thm_GlobalTheory_Nef_deg_le_two_mul_of_triangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k F : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F], IsFF k F →
  ∀ (g : Place k F → Matrix (Fin 2) (Fin 2) F), admitted g → (∀ v, g v 1 0 = 0) → ∀ b : ℝ, LinesLE g b → (deg g : ℝ) ≤ 2 * b := by
  first | exact @GlobalTheory.Nef.deg_le_two_mul_of_triangular | exact GlobalTheory.Nef.deg_le_two_mul_of_triangular | (intros; apply GlobalTheory.Nef.deg_le_two_mul_of_triangular <;> assumption)
end _root_.GlobalTheory.T
