-- Prove2me | solution 1 for GlobalTheory.OldSpace.slash_toGL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:05:08.573301+00:00
-- url     : https://prove2.me/submissions/a9718f19-4c83-4fc5-ba9e-abc63d7c1806

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpace
import Theorems.hex_b0.hex_64.Thm_GlobalTheory_OldSpace_toGL_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.OldSpace
namespace GlobalTheory.OldSpace
theorem _root_.solution (k : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] toGL A) τ = f (toGL A • τ) * ((A.det : ℝ) : ℂ) ^ (k - 1) * ((A 1 0 : ℂ) * τ + A 1 1) ^ (-k) := by
  rw [ModularForm.slash_apply, sigma_toGL A hA, det_toGL A hA.ne']
  have h0 : (0 : ℝ) ≤ (A.det : ℝ) := by exact_mod_cast hA.le
  rw [abs_of_nonneg h0]
  simp [UpperHalfPlane.denom, toGL_apply A hA.ne']
end GlobalTheory.OldSpace
