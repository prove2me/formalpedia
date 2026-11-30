-- Prove2me | solution 1 for GlobalTheory.OldSpace.hecke_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:07:16.931588+00:00
-- url     : https://prove2.me/submissions/6662badf-c6b7-4ac8-96c6-3bac241cad31

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_f0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_FinDim
import Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpace
import Theorems.hex_ca.hex_9c.Thm_GlobalTheory_OldSpace_tq_eq
import Theorems.hex_15.hex_4e.Thm_GlobalTheory_OldSpace_lev_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b0.hex_c6.Thm_GlobalTheory_HeckeFamilyMatrices_SemisimpleLevelOne_lev_one
import Theorems.hex_54.hex_cf.Thm_GlobalTheory_SlashUpperTriangularMatrices_bridge
import Theorems.hex_0e.hex_76.Thm_GlobalTheory_SlashUpperTriangularMatrices_tq_eq
import Theorems.hex_a2.hex_d1.Thm_GlobalTheory_T_heckeTOperatorExplicit_cuspForm
import Theorems.hex_52.hex_d7.Thm_GlobalTheory_T_hecke_operator_commutes_diamond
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
theorem _root_.solution : ∀ (N l k : ℕ) (s : SL(2, ℤ)), 5 ≤ N → l.Prime → ¬ l ∣ N → 3 ≤ k → IsDiam N 1 (l : ZMod N) s →
  ∀ (χ : DirichletCharacter ℂ N) (f : CuspForm (CongruenceSubgroup.Gamma1 N) (k : ℤ)),
    (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → ⇑f ∣[(k : ℤ)] γ = χ ((mat γ 1 1 : ℤ) : ZMod N) • ⇑f) →
    ∃ g : CuspForm (CongruenceSubgroup.Gamma1 N) (k : ℤ),
      (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → ⇑g ∣[(k : ℤ)] γ = χ ((mat γ 1 1 : ℤ) : ZMod N) • ⇑g) ∧
      ⇑g = TqF (k : ℤ) l s ⇑f := by
  intro N l k s hN hl hlN _ hs χ f hf
  obtain ⟨-, -, hT, hD, -⟩ := GlobalTheory.SlashUpperTriangularMatrices.bridge
  have hN0 : 0 < N := by omega
  have hlN' : ¬ l ∣ N * 1 := by rwa [mul_one]
  have hs' : GlobalTheory.Hk.IsDia N 1 l s := (hD N 1 l s).1 (by simpa using hs)
  have h1 := GlobalTheory.T.heckeTOperatorExplicit_cuspForm N 1 l k s hN0 hl hlN' hs'
  have h2 := fun (d : ℤ) (ρ : SL(2, ℤ)) (hρ : GlobalTheory.Hk.IsDia N 1 d ρ) =>
    GlobalTheory.T.hecke_operator_commutes_diamond N 1 l k d s ρ hN0 hl hlN' hs' hρ
  rw [lev_one] at h1 h2
  obtain ⟨g, hg⟩ := h1 f
  rw [← hT _ _ _ _ hl.pos] at hg
  refine ⟨g, fun γ hγ => ?_, hg⟩
  have hγ' : GlobalTheory.Hk.IsDia N 1 (mat γ 1 1) γ := (hD N 1 _ γ).1 ⟨by rwa [mul_one], rfl⟩
  have h3 : GlobalTheory.Hk.heckeT k l s (⇑f ∣[(k : ℤ)] γ) = GlobalTheory.Hk.heckeT k l s ⇑f ∣[(k : ℤ)] γ :=
    h2 _ γ hγ' (ModularFormClass.modularForm f)
  rw [← hT _ _ _ _ hl.pos, ← hT _ _ _ _ hl.pos, hf γ hγ] at h3
  rw [hg, ← h3, tq_eq N k l hl.pos s χ hs _ (hasChi_smul _ hf), tq_eq N k l hl.pos s χ hs _ hf]
  change uL k l (_ • ⇑f) + χ (l : ZMod N) • vL k l hl.pos (_ • ⇑f) =
    _ • (uL k l ⇑f + χ (l : ZMod N) • vL k l hl.pos ⇑f)
  rw [map_smul, map_smul]
  module
end GlobalTheory.OldSpace
