-- Prove2me | solution 1 for GlobalTheory.HkInv.det_tqFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:40:58.137995+00:00
-- url     : https://prove2.me/submissions/d3d9d433-7559-4f90-9949-78d380ecec4d

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_eb.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperTriangularMulEqMulUpperTriangularGamma1InteStatement
import Definitions.hex_3a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperMulEqMulDiamondDiagGamma1InterGamma0Statement
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondDiagMulEqMulOfDvdLowerLeftGamma1InterGammStatement
import Definitions.hex_82.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondDiagMulEqMulUpperTriangularOfNotDvdLowerLStatement
import Definitions.hex_e1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesCosetsDistinctStatement
import Definitions.hex_43.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTSlashInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HkInv
open GlobalTheory.HeckeFamilyMatrices
namespace GlobalTheory.HkInv
theorem _root_.solution (q : ℕ) (hq : 0 < q) (σ : SL(2, ℤ)) (i : Fin (q + 1)) : (tqFam q σ i).det ≠ 0 := by
  unfold tqFam
  split_ifs
  · simp [Matrix.det_fin_two_of, hq.ne']
  · rw [Matrix.det_mul]; simp [dg, Matrix.det_fin_two_of, hq.ne']
end GlobalTheory.HkInv
