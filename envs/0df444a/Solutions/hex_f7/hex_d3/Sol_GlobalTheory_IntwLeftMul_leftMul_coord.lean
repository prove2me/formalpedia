-- Prove2me | solution 1 for GlobalTheory.IntwLeftMul.leftMul_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:36.098908+00:00
-- url     : https://prove2.me/submissions/7f557a1f-4ddb-46f5-bc01-872e328c53e5

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMatrixCoefficients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.IntwLeftMul
namespace GlobalTheory.IntwLeftMul
theorem _root_.solution {G : Type} {m : ℕ} (A : G → Matrix (Fin m) (Fin m) ℂ) (k : G)
    (v : EuclideanSpace ℂ (Fin (m * m))) (i j : Fin m) :
    (leftMul A k v) (finProdFinEquiv (i, j)) = ∑ l, A k i l * v (finProdFinEquiv (l, j)) := by
  unfold leftMul
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
end GlobalTheory.IntwLeftMul
