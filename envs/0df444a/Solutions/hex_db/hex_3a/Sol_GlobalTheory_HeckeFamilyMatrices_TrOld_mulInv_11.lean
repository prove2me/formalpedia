-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.TrOld.mulInv_11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:06:56.650958+00:00
-- url     : https://prove2.me/submissions/949d8348-3384-4657-97b3-9f385f54ed48

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.TrOld
namespace GlobalTheory.HeckeFamilyMatrices.TrOld
theorem _root_.solution (x y : SL(2, ℤ)) : mat (x * y⁻¹) 1 1 = -(mat x 1 0 * mat y 0 1) + mat x 1 1 * mat y 0 0 := by
  simp [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
end GlobalTheory.HeckeFamilyMatrices.TrOld
