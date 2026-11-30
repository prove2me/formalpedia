-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.SsD.toGL_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:09:50.852105+00:00
-- url     : https://prove2.me/submissions/7b71647a-129e-4fe9-b9f0-3634adad6019

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_49.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondGenEigenEigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SsD
namespace GlobalTheory.HeckeFamilyMatrices.SsD
theorem _root_.solution (σ : SL(2, ℤ)) : toGL (mat σ) = (σ : GL (Fin 2) ℝ) := by
  have h : (mat σ).det ≠ 0 := by simp [mat]
  unfold toGL
  rw [dif_neg h]
  ext i j
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, mat]
end GlobalTheory.HeckeFamilyMatrices.SsD
