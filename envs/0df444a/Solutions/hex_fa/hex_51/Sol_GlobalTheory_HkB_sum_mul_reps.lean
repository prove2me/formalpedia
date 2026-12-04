-- Prove2me | solution 1 for GlobalTheory.HkB.sum_mul_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:24.610535+00:00
-- url     : https://prove2.me/submissions/e09fda5a-1571-428f-88c7-cefe82352dd9

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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



set_option autoImplicit false
open GlobalTheory GlobalTheory.HkB
open Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G)
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace GlobalTheory.HkB
theorem _root_.solution (ρ : Γ →* Module.End ℂ W) {J L : Subgroup G} {χ : J →* ℂˣ}
    (hχ : ∀ k : J, (k : G) ∈ L → χ k = 1) {x : G} {A B : Finset G} (hA : IsDC J x A) (hB : IsDC J x B)
    (hAL : ∀ a ∈ A, a ∈ L) (hBL : ∀ b ∈ B, b ∈ L) {F : G → W} (hF : F ∈ AdForms ι ρ J χ)
    {k : G} (hkJ : k ∈ J) (hkL : k ∈ L) (h : G) :
    ∑ a ∈ A, F (h * k * a) = ∑ b ∈ B, F (h * b) := by
  have hF' : ∀ (γ : Γ) (g : G) (j : J), F (ι γ * g * j) = (χ j : ℂ) • ρ γ (F g) := hF
  have hterm : ∀ a ∈ A, ∀ b ∈ B, b⁻¹ * (k * a) ∈ J → F (h * k * a) = F (h * b) := by
    intro a ha b hb hJ
    have e : h * k * a = ι 1 * (h * b) * ((⟨b⁻¹ * (k * a), hJ⟩ : J) : G) := by simp [mul_assoc]
    rw [e, hF', hχ ⟨b⁻¹ * (k * a), hJ⟩ (L.mul_mem (L.inv_mem (hBL b hb)) (L.mul_mem hkL (hAL a ha)))]
    simp
  have exB : ∀ a ∈ A, ∃ b, b ∈ B ∧ b⁻¹ * (k * a) ∈ J := by
    intro a ha
    obtain ⟨k₁, k₂, hk⟩ := hA.1 a ha
    exact (hB.2 _ ⟨⟨k, hkJ⟩ * k₁, k₂, by rw [hk]; simp [mul_assoc]⟩).exists
  have exA : ∀ b ∈ B, ∃ a, a ∈ A ∧ a⁻¹ * (k⁻¹ * b) ∈ J := by
    intro b hb
    obtain ⟨k₁, k₂, hk⟩ := hB.1 b hb
    exact (hA.2 _ ⟨⟨k, hkJ⟩⁻¹ * k₁, k₂, by rw [hk]; simp [mul_assoc]⟩).exists
  choose! φ hφB hφJ using exB
  choose! ψ hψA hψJ using exA
  refine Finset.sum_nbij' φ ψ hφB hψA ?_ ?_ ?_
  · intro a ha
    obtain ⟨k₁, k₂, hk⟩ := hB.1 (φ a) (hφB a ha)
    have hg : ∃ k₁ k₂ : J, k⁻¹ * φ a = (k₁ : G) * x * k₂ :=
      ⟨⟨k, hkJ⟩⁻¹ * k₁, k₂, by rw [hk]; simp [mul_assoc]⟩
    refine (hA.2 _ hg).unique ⟨hψA _ (hφB a ha), hψJ _ (hφB a ha)⟩ ⟨ha, ?_⟩
    rw [show a⁻¹ * (k⁻¹ * φ a) = ((φ a)⁻¹ * (k * a))⁻¹ by group]
    exact J.inv_mem (hφJ a ha)
  · intro b hb
    obtain ⟨k₁, k₂, hk⟩ := hA.1 (ψ b) (hψA b hb)
    have hg : ∃ k₁ k₂ : J, k * ψ b = (k₁ : G) * x * k₂ :=
      ⟨⟨k, hkJ⟩ * k₁, k₂, by rw [hk]; simp [mul_assoc]⟩
    refine (hB.2 _ hg).unique ⟨hφB _ (hψA b hb), hφJ _ (hψA b hb)⟩ ⟨hb, ?_⟩
    rw [show b⁻¹ * (k * ψ b) = ((ψ b)⁻¹ * (k⁻¹ * b))⁻¹ by group]
    exact J.inv_mem (hψJ b hb)
  · intro a ha
    exact hterm a ha (φ a) (hφB a ha) (hφJ a ha)
end GlobalTheory.HkB
