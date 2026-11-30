-- Prove2me | solution 1 for GlobalTheory.OldSpace.tq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:00:32.35052+00:00
-- url     : https://prove2.me/submissions/4990abdd-d7e3-4d22-a822-e71b77f9fc5f

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpace
import Theorems.hex_52.hex_71.Thm_GlobalTheory_OldSpace_toGL_mat
import Theorems.hex_91.hex_4c.Thm_GlobalTheory_OldSpace_toGL_mul
import Theorems.hex_e2.hex_1a.Thm_GlobalTheory_OldSpace_tqFam_castSucc
import Theorems.hex_4a.hex_5c.Thm_GlobalTheory_OldSpace_tqFam_last
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_31.hex_33.Thm_GlobalTheory_SlashUpperTriangularMatrices_toGL_mul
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
theorem _root_.solution (N : ℕ) (k : ℤ) (l : ℕ) (hl : 0 < l) (s : SL(2, ℤ)) (χ : DirichletCharacter ℂ N)
    (hs : IsDiam N 1 (l : ZMod N) s) (f : ℍ → ℂ)
    (hf : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → f ∣[k] γ = χ ((mat γ 1 1 : ℤ) : ZMod N) • f) :
    TqF k l s f = UlF k l f + χ (l : ZMod N) • (f ∣[k] toGL (dg l 1)) := by
  have hl0 : (0 : ℤ) < l := by exact_mod_cast hl
  show (∑ i, f ∣[k] toGL (tqFam l s i)) = (∑ j, f ∣[k] toGL (ulFam l j)) + _
  rw [Fin.sum_univ_castSucc]
  simp only [tqFam_castSucc]
  congr 1
  · have e := tqFam_last l s
    have hs1 : s ∈ CongruenceSubgroup.Gamma0 N := by simpa using hs.1
    have hsd : (mat s).det ≠ 0 := by simp [mat]
    have hD : (dg (l : ℤ) 1).det ≠ 0 := by rw [det_dg]; omega
    rw [e, toGL_mul _ _ hsd hD, SlashAction.slash_mul, toGL_mat]
    have h2 : f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ s) = χ (l : ZMod N) • f := by
      have := hf s hs1
      rw [hs.2] at this
      exact this
    rw [h2, slash_smul_toGL k _ (by rw [det_dg]; exact hl0)]
end GlobalTheory.OldSpace
