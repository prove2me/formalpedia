-- Prove2me | solution 1 for Formalism.L2.AlgTh.index_product_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:22:01.92151+00:00
-- url     : https://prove2.me/submissions/6992997b-697c-4424-a4b7-efb77b039a49

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_02.hex_da.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LinearSubstitutionDiagonal
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_0e.hex_df.Thm_Formalism_L2_AlgTh_SC_mem_cLat
import Theorems.hex_c5.hex_d9.Thm_Formalism_L2_AlgTh_SC_relIdx_cLat
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open scoped BigOperators ComplexConjugate
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (matH IsLat IsReps opU sumU taylorMv relIdx imgLat repsExist)
open Formalism.L2.Th1.G (linSub)
namespace KerA
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
end KerA
open KerA
private theorem card_quotient_eq_card_of_isReps {V : Type*} [AddCommGroup V] [Module ℂ V] {Λ₁ Λ₂ : AddSubgroup V}
    {S : Finset V} (hS : IsReps Λ₁ Λ₂ S) : Nat.card (↥Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂) = S.card := by
  classical
  obtain ⟨hS2, hSd, hSc⟩ := hS
  let φ : S → ↥Λ₂ ⧸ Λ₁.addSubgroupOf Λ₂ := fun x => QuotientAddGroup.mk ⟨x.1, hS2 x.1 x.2⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y hxy
      have h := (QuotientAddGroup.eq).1 hxy
      rw [AddSubgroup.mem_addSubgroupOf] at h
      have h' : (y : V) - x ∈ Λ₁ := by simpa [neg_add_eq_sub] using h
      exact Subtype.ext (hSd y.1 y.2 x.1 x.2 h').symm
    · intro c
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
      obtain ⟨x, hx, hzx⟩ := hSc z.1 z.2
      refine ⟨⟨x, hx⟩, ?_⟩
      apply (QuotientAddGroup.eq).2
      rw [AddSubgroup.mem_addSubgroupOf]
      simpa [neg_add_eq_sub] using hzx
  rw [← Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card, Fintype.card_coe]
namespace KerA
end KerA
end Formalism.L2.AlgTh
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (matH IsLat IsReps opU sumU taylorMv relIdx imgLat repsExist)
open Formalism.L2.Th1.G (linSub)
open KerA
namespace Formalism.L2.AlgTh
theorem _root_.solution : IdxPi := by
  intro n _ Λ hL p hp π hπ hπΛ hπ'Λ Sa hSa
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hπ0 : π ≠ 0 := by
    rintro rfl
    apply hp0
    rw [← hπ]
    simp
  have hπ'0 : conj π ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact hπ0
  have hr1 : π / conj π * (conj π / π) = 1 := by field_simp
  have hr2 : π / conj π * conj π = π := div_mul_cancel₀ _ hπ'0
  have hr3 : conj π / π * π = conj π := div_mul_cancel₀ _ hπ0
  obtain ⟨hA1, hA2, hA3⟩ := hSa
  classical
  have hinj : Function.Injective (fun x : n → ℂ => (π / conj π) • x) :=
    smul_right_injective _ (div_ne_zero hπ0 hπ'0)
  have hSb : IsReps (cLat π Λ) Λ (Sa.image fun x => (π / conj π) • x) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, rfl⟩ := SC.mem_cLat.1 (hA1 a ha)
      show (π / conj π) • ((conj π / π) • w) ∈ Λ
      rw [smul_smul, hr1, one_smul]
      exact hw
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨w, hw, hwe⟩ := SC.mem_cLat.1 hxy
      have hab : a - b ∈ cLat (conj π) Λ := by
        refine SC.mem_cLat.2 ⟨w, hw, ?_⟩
        have e : a - b = (conj π / π) • ((π / conj π) • a - (π / conj π) • b) := by
          rw [smul_sub, smul_smul, smul_smul, mul_comm (conj π / π) (π / conj π), hr1, one_smul, one_smul]
        rw [e, ← hwe, smul_smul, hr3]
      show (π / conj π) • a = (π / conj π) • b
      rw [hA2 a ha b hb hab]
    · intro y hy
      have hy' : (conj π / π) • y ∈ cLat (conj π / π) Λ := SC.mem_cLat.2 ⟨y, hy, rfl⟩
      obtain ⟨a, ha, hd⟩ := hA3 _ hy'
      obtain ⟨w, hw, hwe⟩ := SC.mem_cLat.1 hd
      refine ⟨(π / conj π) • a, Finset.mem_image.2 ⟨a, ha, rfl⟩, SC.mem_cLat.2 ⟨w, hw, ?_⟩⟩
      have e : y - (π / conj π) • a = (π / conj π) • ((conj π / π) • y - a) := by
        rw [smul_sub, smul_smul, hr1, one_smul]
      rw [e, ← hwe, smul_smul, hr2]
  have hcard := Finset.card_image_of_injective Sa hinj
  have hidx := SC.relIdx_cLat Λ hL π hπ0 hπΛ
  have hns : Complex.normSq π = p := by
    have h := Complex.mul_conj π
    rw [hπ] at h
    exact_mod_cast h.symm
  rw [hns] at hidx
  have hrel : relIdx (cLat π Λ) Λ = (Sa.image fun x => (π / conj π) • x).card := by
    rw [← card_quotient_eq_card_of_isReps hSb]
    rfl
  rw [← hcard, ← hrel]
  exact_mod_cast hidx
end Formalism.L2.AlgTh
