-- Prove2me | solution 1 for GlobalTheory.SteinitzOrder.lattice_eq_steinitz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:16:31.410129+00:00
-- url     : https://prove2.me/submissions/0efc509e-3a47-40de-964c-df939c1dd87b

import Mathlib
import Definitions.hex_d3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableRisingS
import Definitions.hex_57.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegersOfMemHatO
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderLatticeEqSteinitzFormCm
import Theorems.hex_fd.hex_51.Thm_GlobalTheory_SteinitzOrder_exists_nat_mul_mem_lattice
import Theorems.hex_c0.hex_8f.Thm_GlobalTheory_SteinitzOrder_exists_int_integral
import Theorems.hex_4b.hex_fd.Thm_GlobalTheory_SteinitzOrder_lam_mem
import Theorems.hex_4d.hex_9c.Thm_GlobalTheory_SteinitzOrder_lam_self
import Theorems.hex_2f.hex_37.Thm_GlobalTheory_SteinitzOrder_mem_of_lam_eq
import Theorems.hex_18.hex_75.Thm_GlobalTheory_SteinitzOrder_isFractional_latF
import Theorems.hex_4e.hex_b4.Thm_GlobalTheory_SteinitzOrder_isFractional_latB
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_CMVal_algebraMap_mem_orderC
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_32.hex_da.Thm_GlobalTheory_CMVal_mul_mem_lattice
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ea.hex_db.Thm_GlobalTheory_WeightTwoSum_dz_apply
import Theorems.hex_f8.hex_24.Thm_GlobalTheory_WeightTwoSum_dzbar_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.WeightTwoSum.dz_apply
attribute [local simp] GlobalTheory.WeightTwoSum.dzbar_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SteinitzOrder
namespace GlobalTheory.SteinitzOrder
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (c : Ideal (OF E)) (y : (Af E)ˣ), c ≠ ⊥ →
    ∀ θ : E, θ ∉ maximalRealSubfield E → ∃ (𝔞 𝔟 : Frac (maximalRealSubfield E)) (a₀ : maximalRealSubfield E),
      ∀ x : E, x ∈ lattice c y ↔ ∃ a ∈ latM 𝔞, ∃ b ∈ (𝔟 : FractionalIdeal (𝓞 (maximalRealSubfield E))⁰ (maximalRealSubfield E)),
        x = (a : E) + (b : E) * (θ + (a₀ : E)) := by
  intro E _ _ _ c y hc θ hθ
  obtain ⟨m, hm, hmL⟩ := exists_nat_mul_mem_lattice hc y
  obtain ⟨k, hk, hkθ⟩ := exists_int_integral θ
  let MI : FractionalIdeal (OF E)⁰ (maximalRealSubfield E) := ⟨latF c y, isFractional_latF c y⟩
  let BI : FractionalIdeal (OF E)⁰ (maximalRealSubfield E) := ⟨latB c y θ, isFractional_latB c y hθ⟩
  have hM0 : MI ≠ 0 := by
    intro h
    have h1 : ((m : maximalRealSubfield E)) ∈ MI := by
      show (((m : maximalRealSubfield E)) : E) ∈ lattice c y
      simpa using hmL 1
    rw [h, FractionalIdeal.mem_zero_iff] at h1
    exact hm.ne' (by exact_mod_cast h1)
  have hB0 : BI ≠ 0 := by
    intro h
    have h1 : (((m * k : ℤ) : maximalRealSubfield E)) ∈ BI := by
      refine ⟨(m : E) * ((k : E) * θ), ?_, ?_⟩
      · exact hmL ⟨_, hkθ⟩
      · have e : (m : E) * ((k : E) * θ) = (((m * k : ℤ) : maximalRealSubfield E) : E) * θ := by push_cast; ring
        rw [e, lam_mul, lam_self hθ, mul_one]
    rw [h, FractionalIdeal.mem_zero_iff] at h1
    have h2 : (m * k : ℤ) = 0 := by exact_mod_cast h1
    exact mul_ne_zero (by exact_mod_cast hm.ne') hk h2
  have key : ∀ z ∈ BI * BI⁻¹, ∃ w : E, lam θ w = (z : E) ∧ ∀ b ∈ BI, (b : E) * w ∈ lattice c y := by
    intro z hz
    refine FractionalIdeal.mul_induction_on hz ?_ ?_
    · intro i hi j hj
      obtain ⟨x, hx, hix⟩ := hi
      refine ⟨(j : E) * x, by rw [lam_mul, hix]; push_cast; ring, fun b hb => ?_⟩
      have hbj : b * j ∈ (1 : FractionalIdeal (OF E)⁰ (maximalRealSubfield E)) := by
        rw [← mul_inv_cancel₀ hB0]
        exact FractionalIdeal.mul_mem_mul hb hj
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1 hbj
      have h1 := mul_mem_lattice (algebraMap_mem_orderC c r) hx
      have h2 : algebraMap (OF E) E r = ((b * j : maximalRealSubfield E) : E) := congrArg Subtype.val hr
      rw [h2] at h1
      convert h1 using 1
      push_cast; ring
    · rintro x x' ⟨w, hw, hwb⟩ ⟨w', hw', hwb'⟩
      exact ⟨w + w', by rw [lam_add, hw, hw']; push_cast; rfl, fun b hb => by
        rw [mul_add]; exact (latticeSub c y).add_mem (hwb b hb) (hwb' b hb)⟩
  obtain ⟨ω, hω, hωB⟩ := key 1 (by rw [mul_inv_cancel₀ hB0]; exact FractionalIdeal.one_mem_one _)
  have hω1 : lam θ ω = 1 := by simpa using hω
  have ha₀ : ω - θ ∈ maximalRealSubfield E := by
    have h := mem_of_lam_eq hθ hω1 θ
    rw [lam_self hθ, one_mul] at h
    have h' := neg_mem h
    rwa [neg_sub] at h'
  obtain ⟨a₀, ha₀'⟩ : ∃ a₀ : maximalRealSubfield E, (a₀ : E) = ω - θ := ⟨⟨ω - θ, ha₀⟩, rfl⟩
  have hθa : θ + (a₀ : E) = ω := by rw [ha₀']; ring
  let 𝔡 : FractionalIdeal (𝓞 (maximalRealSubfield E))⁰ (maximalRealSubfield E) :=
    ((differentIdeal ℤ (𝓞 (maximalRealSubfield E)) : Ideal (𝓞 (maximalRealSubfield E))) :
      FractionalIdeal (𝓞 (maximalRealSubfield E))⁰ (maximalRealSubfield E))
  have h𝔡 : 𝔡 ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have h𝔡M : 𝔡 * MI ≠ 0 := mul_ne_zero h𝔡 hM0
  have hlatM : latM (Units.mk0 (𝔡 * MI) h𝔡M)⁻¹ = MI := by
    rw [latM, inv_inv, Units.val_mk0]
    exact inv_mul_cancel_left₀ h𝔡 MI
  refine ⟨(Units.mk0 (𝔡 * MI) h𝔡M)⁻¹, Units.mk0 BI hB0, a₀, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hb : (⟨lam θ x, lam_mem θ x⟩ : maximalRealSubfield E) ∈ BI := ⟨x, hx, rfl⟩
    refine ⟨⟨x - lam θ x * ω, mem_of_lam_eq hθ hω1 x⟩, ?_, ⟨lam θ x, lam_mem θ x⟩, by simpa using hb, ?_⟩
    · rw [hlatM]
      have h3 := hωB ⟨lam θ x, lam_mem θ x⟩ hb
      simp only at h3
      have h4 : x - lam θ x * ω ∈ latticeSub c y := (latticeSub c y).sub_mem hx h3
      exact h4
    · rw [hθa]
      simp only
      ring
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [hlatM] at ha
    rw [Units.val_mk0] at hb
    rw [hθa]
    have h3 := hωB b hb
    have h4 : (a : E) + (b : E) * ω ∈ latticeSub c y := (latticeSub c y).add_mem ha h3
    exact h4
end GlobalTheory.SteinitzOrder
