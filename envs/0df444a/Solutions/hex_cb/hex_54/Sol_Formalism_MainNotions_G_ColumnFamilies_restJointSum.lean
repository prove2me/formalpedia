-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restJointSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:49:12.987606+00:00
-- url     : https://prove2.me/submissions/87c76912-6bed-4562-8d6b-93594b06d585

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Theorems.hex_3d.hex_83.Thm_Formalism_MainNotions_G_ColumnFamilies_component_le_component_sum
import Theorems.hex_d8.hex_40.Thm_Formalism_MainNotions_G_ColumnFamilies_basis_mem_plane
import Theorems.hex_f4.hex_1d.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_iSup_of_split
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
section dec
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {W : I → Submodule K V} {e : I → Module.End K V}
end dec
section main
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
private theorem mem_span_image_iInter_of_forall_mem_span {ι' : Type} [Nonempty ι'] (A : ι' → Set X) (x : V)
    (hA : ∀ k, x ∈ Submodule.span K (J.b '' A k)) : x ∈ Submodule.span K (J.b '' ⋂ k, A k) := by
  obtain ⟨k0⟩ := ‹Nonempty ι'›
  obtain ⟨l0, hl0, hl0x⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp (hA k0)
  refine (Finsupp.mem_span_image_iff_linearCombination K).mpr ⟨l0, ?_, hl0x⟩
  rw [Finsupp.mem_supported]
  intro y hy
  rw [Set.mem_iInter]
  intro k
  obtain ⟨lk, hlk, hlkx⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp (hA k)
  have hkk : lk = l0 := J.li (hlkx.trans hl0x.symm)
  rw [hkk, Finsupp.mem_supported] at hlk
  exact hlk hy
end main
section sum
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)
end sum
end Formalism.MainNotions.G.ColumnFamilies
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : RestJointSum := by
  intro K V _ _ _ κ _ _ Λ X _ J pi hdom hdown
  classical
  have hlowi : ∀ i, J.Pl ⊓ componentSum J i (pi i) = Submodule.span K (J.b '' {x | J.P x i ∈ pi i}) :=
    fun i => J.low i (pi i) (hdom i) (hdown i)
  apply le_antisymm
  · intro x hx
    obtain ⟨hxP, hxS⟩ := Submodule.mem_inf.mp hx
    have hle : (⨆ q ∈ {q : ∀ i, Λ i | ∀ i, q i ∈ pi i}, ⨅ i, J.W i (q i)) ≤ ⨅ i, componentSum J i (pi i) :=
      iSup₂_le fun q hq => le_iInf fun i => (iInf_le _ i).trans (component_le_component_sum J i (pi i) (q i) (hq i))
    have hxT := (Submodule.mem_iInf _).mp (hle hxS)
    have hA : ∀ i, x ∈ Submodule.span K (J.b '' {y | J.P y i ∈ pi i}) := fun i => by
      rw [← hlowi]; exact Submodule.mem_inf.mpr ⟨hxP, hxT i⟩
    have := mem_span_image_iInter_of_forall_mem_span J (fun i => {y | J.P y i ∈ pi i}) x hA
    have hset : {y | ∀ i, J.P y i ∈ pi i} = ⋂ i, {y | J.P y i ∈ pi i} := by ext y; simp
    rw [hset]; exact this
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    refine Submodule.mem_inf.mpr ⟨basis_mem_plane J y, ?_⟩
    apply mem_iSup_of_split J pi Finset.univ (J.b y) (J.P y) hy
    · intro i
      have : J.b y ∈ J.Pl ⊓ componentSum J i (pi i) := by
        rw [hlowi]; exact Submodule.subset_span ⟨y, hy i, rfl⟩
      exact (Submodule.mem_inf.mp this).2
    · intro i hi; exact absurd (Finset.mem_univ i) hi
end Formalism.MainNotions.G.ColumnFamilies
