-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JacquetBridge.hasFiniteLength_jacU_of_labelling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:51.190836+00:00
-- url     : https://prove2.me/submissions/a3daf4f9-9eca-4c25-b0c5-1dcc91ebc6f9

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Theorems.hex_4d.hex_48.Thm_GlobalTheory_CompanionTheory_JacquetBridge_mem_unipotentRadical_iff
import Theorems.hex_24.hex_d3.Thm_GlobalTheory_CompanionTheory_JacquetBridge_leviMap_surjective
import Theorems.hex_30.hex_ab.Thm_GlobalTheory_CompanionTheory_JacquetBridge_hasFiniteLength_of_twist
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_of_surjective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_SmGL_hasFiniteLength_comp_iff
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_82.hex_49.Thm_GroundTheory_Automorphic_IsSubquotient_jacquetRep
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_59.hex_85.Thm_GroundTheory_Automorphic_hasFiniteLength_of_surjective
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacquetBlocks
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetBridge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
  [∀ a, DecidableEq (m a)] {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.JacquetBridge
theorem _root_.solution (e : (Σ a, m a) ≃ Fin N) {β : Fin N → ℕ}
    (hβ : ∀ i j, β i < β j ↔ blk e i < blk e j) (π : Representation ℂ (GL (Fin N) k) V)
    (h : HasFiniteLength (GroundTheory.Automorphic.Parabolic.jacquetRep k N β π)) :
    HasFiniteLength (jacU e π) := by
  have h1 : HasFiniteLength (GroundTheory.Automorphic.Parabolic.jacquetAction k N β π) :=
    hasFiniteLength_of_twist
      ((GroundTheory.Automorphic.Parabolic.invSqrtModular k N β).comp GroundTheory.Automorphic.Parabolic.leviIncl) _ h
  have h2 : HasFiniteLength ((GroundTheory.Automorphic.Parabolic.jacquetAction k N β π).comp (leviMap e hβ)) :=
    (hasFiniteLength_comp_iff _ _ (leviMap_surjective e hβ)).2 h1
  have hU : ∀ u : GL (Fin N) k, u ∈ GroundTheory.Automorphic.Parabolic.unipotentRadical k N β → u ∈ unipRad k e :=
    fun u hu => (mem_unipotentRadical_iff e hβ u).1 hu
  let f : GroundTheory.Automorphic.Parabolic.JacquetModule k N β π →ₗ[ℂ] V ⧸ twKer π (unipRad k e) 1 :=
    Representation.Coinvariants.lift _ (twKer π (unipRad k e) 1).mkQ (fun u => by
      ext v
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      apply Submodule.subset_span
      exact ⟨⟨u, hU u u.2⟩, v, by simp⟩)
  let Φ : Representation.IntertwiningMap ((GroundTheory.Automorphic.Parabolic.jacquetAction k N β π).comp (leviMap e hβ))
      (jacU e π) :=
    ⟨f, fun g => by
      refine Representation.Coinvariants.hom_ext ?_
      ext v
      rfl⟩
  refine hasFiniteLength_of_surjective Φ ?_ h2
  intro y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (twKer π (unipRad k e) 1) y
  exact ⟨Representation.Coinvariants.mk _ v, rfl⟩
end GlobalTheory.CompanionTheory.JacquetBridge
