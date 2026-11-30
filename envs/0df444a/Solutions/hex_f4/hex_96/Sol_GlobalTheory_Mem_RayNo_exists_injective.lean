-- Prove2me | solution 1 for GlobalTheory.Mem.RayNo.exists_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:59:46.75822+00:00
-- url     : https://prove2.me/submissions/d6f1091c-bf31-4d2b-b311-557368c46b5b

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b5.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormOneSevenOneTwo
import Definitions.hex_eb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralOfMemRayI
import Definitions.hex_23.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassNumberBounds
import Theorems.hex_9c.hex_0e.Thm_GlobalTheory_Mem_RayNo_ne_zero_of_sub_one_mem
import Theorems.hex_1a.hex_0f.Thm_GlobalTheory_Mem_RayNo_Rel_refl
import Theorems.hex_68.hex_89.Thm_GlobalTheory_Mem_RayNo_Rel_symm
import Theorems.hex_be.hex_01.Thm_GlobalTheory_Mem_RayNo_Rel_mul
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_68.hex_6d.Thm_GlobalTheory_Mem_RayNo_exists_good
import Theorems.hex_63.hex_ae.Thm_GlobalTheory_Mem_RayNo_rel_span
import Theorems.hex_fd.hex_06.Thm_GlobalTheory_Mem_RayNo_mem_principalRay_of_eq
import Theorems.hex_2b.hex_6a.Thm_GlobalTheory_Mem_RayNo_exists_integral
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
noncomputable section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayNo
open GlobalTheory.Mem.An GlobalTheory.Mem.RayData
variable {K : Type} [Field K] [NumberField K] {𝔮 : Ideal (𝓞 K)}
namespace GlobalTheory.Mem.RayNo
theorem _root_.solution (h𝔮 : 𝔮 ≠ ⊥) :
    ∃ F : (rayI 𝔮 ⧸ (rayP 𝔮).subgroupOf (rayI 𝔮)) → ClassGroup (𝓞 K) × (𝓞 K ⧸ 𝔮), Function.Injective F := by
  have H1 : ∀ ξ : rayI 𝔮 ⧸ (rayP 𝔮).subgroupOf (rayI 𝔮), ∃ (I : Ideal (𝓞 K)) (hI0 : I ≠ ⊥),
      IsCoprime I 𝔮 ∧ (idealUnit I hI0)⁻¹ * (ξ.out : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ rayP 𝔮 :=
    fun ξ => exists_integral h𝔮 _ ξ.out.2
  choose I hI0 hIc hIr using H1
  obtain ⟨c, hc⟩ : ∃ c : rayI 𝔮 ⧸ (rayP 𝔮).subgroupOf (rayI 𝔮) → ClassGroup (𝓞 K),
      ∀ ξ, c ξ = ClassGroup.mk0 ⟨I ξ, mem_nonZeroDivisors_of_ne_zero (hI0 ξ)⟩ := ⟨_, fun _ => rfl⟩
  have H2 : ∀ ξ, ∃ b : 𝓞 K, IsCoprime (Ideal.span {b}) 𝔮 ∧
      Rel 𝔮 (I ξ) (Ideal.span {b} * I (Function.invFun c (c ξ))) := by
    intro ξ
    obtain ⟨ξ0, hξ0⟩ : ∃ ξ0, ξ0 = Function.invFun c (c ξ) := ⟨_, rfl⟩
    have e : c ξ0 = c ξ := hξ0 ▸ Function.invFun_eq (f := c) ⟨ξ, rfl⟩
    rw [hc, hc] at e
    obtain ⟨x, y, _, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 e.symm
    rw [← hξ0]
    exact exists_good (hIc _) (hIc _) hy hxy
  choose b hbc hbr using H2
  refine ⟨fun ξ => (c ξ, Ideal.Quotient.mk 𝔮 (b ξ)), ?_⟩
  intro ξ η hξη
  simp only [Prod.mk.injEq] at hξη
  obtain ⟨h1, h2⟩ := hξη
  have hq : (idealUnit (I ξ) (hI0 ξ))⁻¹ * idealUnit (I η) (hI0 η) ∈ rayP 𝔮 := by
    by_cases htop : 𝔮 = ⊤
    · rw [hc, hc] at h1
      obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 h1
      exact mem_principalRay_of_eq (hI0 ξ) (hI0 η) hx hy (by rw [htop]; exact Submodule.mem_top)
        (by rw [htop]; exact Submodule.mem_top) hxy
    · have hsub : b ξ - b η ∈ 𝔮 := Ideal.Quotient.eq.1 h2
      have R2 := hbr η
      rw [← h1] at R2
      have R := (hbr ξ).trans (((rel_span (hbc ξ) hsub).mul (Rel.refl _)).trans R2.symm)
      obtain ⟨a, a', ha, ha', e⟩ := R
      exact mem_principalRay_of_eq (hI0 ξ) (hI0 η) (ne_zero_of_sub_one_mem htop ha)
        (ne_zero_of_sub_one_mem htop ha') ha ha' e
  rw [← QuotientGroup.out_eq' ξ, ← QuotientGroup.out_eq' η, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have key := mul_mem (mul_mem (inv_mem (hIr ξ)) hq) (hIr η)
  convert key using 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  group
end GlobalTheory.Mem.RayNo
