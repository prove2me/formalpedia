-- Prove2me | solution 1 for GlobalTheory.LocFinIso.inner_toEuclideanLin_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:32.11453+00:00
-- url     : https://prove2.me/submissions/abc3c2b5-1ca3-45ae-b83c-bfce4e2c8c59

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LocFinIso
open scoped InnerProductSpace
namespace GlobalTheory.LocFinIso
theorem _root_.solution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin m) ℂ) (x y : EuclideanSpace ℂ (Fin m)) :
    ⟪Matrix.toEuclideanLin A x, Matrix.toEuclideanLin A y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have h : A.conjTranspose * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  congr 1
  rw [Matrix.toEuclideanLin_apply, Matrix.toEuclideanLin_apply]
  simp [Matrix.mulVec_mulVec, h]
end GlobalTheory.LocFinIso
