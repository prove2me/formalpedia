-- Prove2me | solution 1 for GlobalTheory.OldSpace.good_of_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:49:22.845962+00:00
-- url     : https://prove2.me/submissions/96e9135e-4a3b-4752-99e3-4b3bd7c666fe

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpace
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
theorem _root_.solution (u : Module.End ℂ (ℍ → ℂ)) (α μ c : ℂ) (hαc : α ^ 2 ≠ c) (G : ℍ → ℂ)
    (h : aeval u (X ^ 2 - C μ * X + C c) G = 0) : Good u α G := by
  by_cases hq : α ^ 2 - μ * α + c = 0
  · have hα : α ≠ 0 := by
      rintro rfl; apply hαc; linear_combination (-1 : ℂ) * hq
    refine ⟨X - C (c / α), ?_, ?_⟩
    · simp only [eval_sub, eval_X, eval_C]
      intro h0
      apply hαc
      field_simp at h0
      linear_combination h0
    · have hμ : μ = α + c / α := by field_simp; linear_combination (-1 : ℂ) * hq
      have e : (X - C α) * (X - C (c / α)) = X ^ 2 - C μ * X + C c := by
        rw [hμ, C_add]
        have : C c = C α * C (c / α) := by rw [← C_mul]; congr 1; field_simp
        rw [this]; ring
      rw [e]; exact h
  · refine ⟨X ^ 2 - C μ * X + C c, ?_, ?_⟩
    · simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      intro h0; apply hq; linear_combination h0
    · rw [map_mul, Module.End.mul_apply, h, map_zero]
end GlobalTheory.OldSpace
