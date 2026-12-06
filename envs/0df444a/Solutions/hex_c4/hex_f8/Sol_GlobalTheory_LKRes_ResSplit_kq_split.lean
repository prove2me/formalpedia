-- Prove2me | solution 1 for GlobalTheory.LKRes.ResSplit.kq_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:43.831898+00:00
-- url     : https://prove2.me/submissions/cb0b22d6-cc57-4e5a-af00-06605ca8cf45

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_a9.hex_2b.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ValUnitsB
import Definitions.hex_ef.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionBasisStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumFrobeniusGcdStatement
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientsBoundedRootsUnityStatement
import Definitions.hex_47.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusAutomorphismGcdStatement
import Definitions.hex_a9.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedExtensionProductDecomposition
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_LKRes_ResSplit_mem_intR_iff
import Theorems.hex_c5.hex_2a.Thm_GlobalTheory_LKRes_ResSplit_comp_mem_intR
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_82.Thm_Formalism_Q3_CMRootsOfUnity_not_dvd_one
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_dd.hex_db.Thm_GlobalTheory_LKRes_ResSplit_coe_incK
import Theorems.hex_52.hex_35.Thm_GlobalTheory_LKRes_ResSplit_comp_inclK
import Theorems.hex_df.hex_57.Thm_GlobalTheory_LKRes_ResSplit_comp_inclQ
import Theorems.hex_0f.hex_82.Thm_GlobalTheory_LKRes_ResSplit_comp_sigKQ
import Theorems.hex_41.hex_d4.Thm_GlobalTheory_LKRes_ResSplit_eMap_apply
import Theorems.hex_df.hex_58.Thm_GlobalTheory_LKRes_ResSplit_frobenius_pow_root_of_unity
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a6.hex_5c.Thm_GlobalTheory_T_coefficients_bounded_roots_unity
import Theorems.hex_ce.hex_fe.Thm_GlobalTheory_T_exists_frobenius_automorphism_gcd
import Theorems.hex_af.hex_30.Thm_GlobalTheory_T_norm_sum_frobenius_gcd
import Theorems.hex_8d.hex_6f.Thm_GlobalTheory_T_unramified_extension_basis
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
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
import Theorems.hex_1c.hex_41.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_exists_primitiveRoot
import Theorems.hex_48.hex_5e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_mem_Kn_of_pow
import Theorems.hex_6f.hex_42.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_norm_eq_one_of_pow
import Theorems.hex_04.hex_11.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finiteDimensional_Kn
import Theorems.hex_17.hex_59.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finrank_Kn
import Theorems.hex_17.hex_82.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Kn_of_pow
import Theorems.hex_71.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Obar_iff
import Theorems.hex_60.hex_61.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_eq_one_of_pow
import Theorems.hex_f2.hex_60.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_p
import Theorems.hex_1b.hex_1e.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_residue_cardinality_base_field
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes
open scoped TensorProduct
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
namespace GlobalTheory.LKRes.ResSplit
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K →
    ∀ (f r : ℕ), qK p K = p ^ f → 0 < r →
    ∃ (e : KQ p K r ≃+* (Fin (Nat.gcd f r) → Kn p K (r / Nat.gcd f r)))
      (τ : Kn p K (r / Nat.gcd f r) ≃+* Kn p K (r / Nat.gcd f r)),
      (∀ x, (τ x = x ↔ (x : PadicAlgCl p) ∈ K)) ∧ (∀ x, (⇑τ)^[r / Nat.gcd f r] x = x) ∧
      (∀ (a : K) (i : Fin (Nat.gcd f r)), ((e (inclK p K r a) i : Kn p K (r / Nat.gcd f r)) : PadicAlgCl p) = a) ∧
      (∀ (x : KQ p K r) (i : Fin (Nat.gcd f r)) (h : i.val + 1 < Nat.gcd f r),
        e (sigKQ p K r x) i = e x ⟨i.val + 1, h⟩) ∧
      (∀ (x : KQ p K r) (i : Fin (Nat.gcd f r)), i.val + 1 = Nat.gcd f r → ∀ (i0 : Fin (Nat.gcd f r)),
        i0.val = 0 → e (sigKQ p K r x) i = τ (e x i0)) ∧
      (∀ x : KQ p K r, x ∈ intKQ p K r ↔ ∀ i, e x i ∈ GlobalTheory.LKLoc.intR p K (r / Nat.gcd f r)) := by
  intro p _ K hK f r hq hr
  have hp := (Fact.out : p.Prime)
  have h1r : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
  have hN : ¬ p ∣ p ^ r - 1 := by
    intro h
    have h2 : p ∣ 1 := (Nat.dvd_add_right h).1 (by rw [Nat.sub_add_cancel h1r]; exact dvd_pow_self p hr.ne')
    exact hp.not_dvd_one h2
  have hN0 : p ^ r - 1 ≠ 0 := fun h => hN (h ▸ dvd_zero p)
  obtain ⟨ζ, hζ⟩ := UnramifiedExtensions.exists_primitiveRoot (p := p) hN0
  have hζmem : ζ ∈ Qr p r := UnramifiedExtensions.mem_Kn_of_pow (Q0 p) (by rw [residue_cardinality_base_field]; exact hζ.pow_eq_one)
  set ζ' : Qr p r := ⟨ζ, hζmem⟩ with hζ'
  have hfr : ∀ i : ℕ, (frobK p (Q0 p) ^ i) ζ = ζ ^ p ^ i := fun i => frobenius_pow_root_of_unity p hN hζ.pow_eq_one i

  have val : ∀ (c : Fin r → K) (i : ℕ),
      ((comp p K hq r i (∑ j : Fin r, inclK p K r (c j) * inclQ p K r ζ' ^ (j : ℕ)) : Kn p K (r / Nat.gcd f r)) :
        PadicAlgCl p) = ∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ i) ^ (j : ℕ) := by
    intro c i
    rw [map_sum, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, MulMemClass.coe_mul, SubmonoidClass.coe_pow, comp_inclK, comp_inclQ]
    rw [show ((ζ' : Qr p r) : PadicAlgCl p) = ζ from rfl, hfr]

  have key : ∀ c : Fin r → K, (∀ i < Nat.gcd f r, ‖∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ i) ^ (j : ℕ)‖ ≤ 1) →
      ∀ j, ‖(c j : PadicAlgCl p)‖ ≤ 1 := by
    intro c hc j
    refine GlobalTheory.T.coefficients_bounded_roots_unity p (p ^ r - 1) r hN (fun s => ζ ^ p ^ (s : ℕ)) ?_ ?_ (fun j => (c j : PadicAlgCl p)) ?_ j
    · intro s
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro s t hst
      rcases Nat.lt_or_ge r 2 with hr2 | hr2
      · apply Fin.ext
        have := s.2; have := t.2
        omega
      · have hlt : ∀ u : Fin r, p ^ (u : ℕ) < p ^ r - 1 := by
          intro u
          have h1 : p ^ (u : ℕ) ≤ p ^ (r - 1) := Nat.pow_le_pow_right hp.pos (by omega)
          have h2 : p ^ r = p * p ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
          have h3 : 2 ≤ p ^ (r - 1) := le_trans hp.two_le (by
            calc p = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ (r - 1) := Nat.pow_le_pow_right hp.pos (by omega))
          have h4 : 2 * p ^ (r - 1) ≤ p * p ^ (r - 1) := Nat.mul_le_mul_right _ hp.two_le
          omega
        have h5 := hζ.pow_inj (hlt s) (hlt t) hst
        exact Fin.ext (Nat.pow_right_injective hp.two_le h5)
    · intro s
      obtain ⟨i, hi, heq⟩ := GlobalTheory.T.norm_sum_frobenius_gcd p K hK f r hq hr ζ hζ.pow_eq_one c s
      rw [heq]
      exact hc i hi

  have inj : Function.Injective (eMap p K hq r) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := GlobalTheory.T.unramified_extension_basis p K r hr ζ' hζ x
    have hz : ∀ i < Nat.gcd f r, ∑ j : Fin r, (c j : PadicAlgCl p) * (ζ ^ p ^ i) ^ (j : ℕ) = 0 := by
      intro i hi
      rw [← val c i]
      have h1 := congrFun hx ⟨i, hi⟩
      rw [eMap_apply] at h1
      rw [h1]
      rfl
    have hc0 : ∀ j, c j = 0 := by
      intro j
      by_contra hcj
      have h1 := key (fun k => ((p : K)⁻¹ * (c j)⁻¹) * c k) (by
        intro i hi
        have h2 : ∑ k : Fin r, (((((p : K)⁻¹ * (c j)⁻¹) * c k : K)) : PadicAlgCl p) * (ζ ^ p ^ i) ^ (k : ℕ) =
            (((p : K)⁻¹ * (c j)⁻¹ : K) : PadicAlgCl p) *
              ∑ k : Fin r, (c k : PadicAlgCl p) * (ζ ^ p ^ i) ^ (k : ℕ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [MulMemClass.coe_mul, mul_assoc]
        rw [h2, hz i hi, mul_zero, norm_zero]
        exact zero_le_one) j
      have h3 : ((p : K)⁻¹ * (c j)⁻¹) * c j = (p : K)⁻¹ := by
        rw [mul_assoc, inv_mul_cancel₀ hcj, mul_one]
      simp only [h3] at h1
      have h5 : (((p : K)⁻¹ : K) : PadicAlgCl p) = (p : PadicAlgCl p)⁻¹ := by simp
      rw [h5, norm_inv, norm_p] at h1
      rw [inv_inv] at h1
      have h4 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      linarith
    simp [hc0]

  haveI hQf : FiniteDimensional ℚ_[p] (Qr p r) := finiteDimensional_Kn p (Q0 p) inferInstance hr
  haveI hKQf : FiniteDimensional ℚ_[p] (KQ p K r) := inferInstanceAs (FiniteDimensional ℚ_[p] (K ⊗[ℚ_[p]] Qr p r))
  haveI hLf : FiniteDimensional ℚ_[p] (Kn p K (r / Nat.gcd f r)) :=
    finiteDimensional_Kn p K hK (Nat.div_pos (Nat.gcd_le_right _ hr) (Nat.gcd_pos_of_pos_right _ hr))
  have dim : Module.finrank ℚ_[p] (KQ p K r) =
      Module.finrank ℚ_[p] (Fin (Nat.gcd f r) → Kn p K (r / Nat.gcd f r)) := by
    have h1 : Module.finrank ℚ_[p] (KQ p K r) = Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] (Qr p r) :=
      Module.finrank_tensorProduct (R := ℚ_[p]) (S := ℚ_[p]) (M := K) (M' := Qr p r)
    rw [h1, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      finrank_Kn p K hK (Nat.div_pos (Nat.gcd_le_right _ hr) (Nat.gcd_pos_of_pos_right _ hr)),
      finrank_Kn p (Q0 p) inferInstance hr, IntermediateField.finrank_bot]
    have h2 : Nat.gcd f r * (r / Nat.gcd f r) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right f r)
    calc _ = Module.finrank ℚ_[p] K * (Nat.gcd f r * (r / Nat.gcd f r)) := by rw [h2, mul_one]
      _ = _ := by ring
  have bij : Function.Bijective (eMap p K hq r) := by
    refine ⟨inj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := (eMap p K hq r).toLinearMap)).1 inj
  obtain ⟨τ, hτK, hτm, hτQ⟩ := GlobalTheory.T.exists_frobenius_automorphism_gcd p K hK f r hq hr
  let e0 := AlgEquiv.ofBijective (eMap p K hq r) bij
  have he : ∀ x i, e0 x i = comp p K hq r i x := fun x i => rfl
  have hlast : ∀ x : KQ p K r, comp p K hq r (Nat.gcd f r) x = τ (comp p K hq r 0 x) := by
    have h : ∀ y : K ⊗[ℚ_[p]] Qr p r, comp p K hq r (Nat.gcd f r) y = τ (comp p K hq r 0 y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero =>
        have z1 : comp p K hq r (Nat.gcd f r) (0 : K ⊗[ℚ_[p]] Qr p r) = 0 := map_zero _
        have z2 : comp p K hq r 0 (0 : K ⊗[ℚ_[p]] Qr p r) = 0 := map_zero _
        rw [z1, z2, map_zero]
      | tmul a b =>
        have h1 : comp p K hq r (Nat.gcd f r) (a ⊗ₜ[ℚ_[p]] b : K ⊗[ℚ_[p]] Qr p r) =
            incK p K _ a * incQ p K hq r ((frobQ p r ^ Nat.gcd f r) b) :=
          Algebra.TensorProduct.productMap_apply_tmul _ _ a b
        have h2 : comp p K hq r 0 (a ⊗ₜ[ℚ_[p]] b : K ⊗[ℚ_[p]] Qr p r) = incK p K _ a * incQ p K hq r b :=
          (Algebra.TensorProduct.productMap_apply_tmul _ _ a b).trans
            (by rw [AlgHom.comp_apply, pow_zero, AlgHom.one_apply])
        rw [h1, h2, map_mul, hτQ, (hτK _).2 (by rw [coe_incK]; exact a.2)]
      | add y z hy hz =>
        have e1 : comp p K hq r (Nat.gcd f r) (y + z) =
            comp p K hq r (Nat.gcd f r) y + comp p K hq r (Nat.gcd f r) z := map_add _ _ _
        have e2 : comp p K hq r 0 (y + z) = comp p K hq r 0 y + comp p K hq r 0 z := map_add _ _ _
        rw [e1, e2, map_add, hy, hz]
    exact h
  refine ⟨e0.toRingEquiv, τ, hτK, hτm, ?_, ?_, ?_, ?_⟩
  · intro a i
    show ((e0 (inclK p K r a) i : Kn p K (r / Nat.gcd f r)) : PadicAlgCl p) = a
    rw [he, comp_inclK]
  · intro x i h
    show e0 (sigKQ p K r x) i = e0 x ⟨i.val + 1, h⟩
    rw [he, he, comp_sigKQ]
  · intro x i hi i0 hi0
    show e0 (sigKQ p K r x) i = τ (e0 x i0)
    rw [he, he, comp_sigKQ, hi, hi0, hlast]
  · intro x
    show x ∈ intKQ p K r ↔ ∀ i, e0 x i ∈ GlobalTheory.LKLoc.intR p K (r / Nat.gcd f r)
    constructor
    · intro hx i
      rw [he]
      exact comp_mem_intR p K hq r i x hx
    · intro h
      obtain ⟨c, rfl⟩ := GlobalTheory.T.unramified_extension_basis p K r hr ζ' hζ x
      have hc : ∀ j, ‖(c j : PadicAlgCl p)‖ ≤ 1 := key c (fun i hi => by
        rw [← val c i, ← mem_intR_iff p K (r / Nat.gcd f r)]
        have h1 := h ⟨i, hi⟩
        rwa [he] at h1)
      have hζi : ζ' ∈ GlobalTheory.LKLoc.intR p (Q0 p) r := by
        rw [mem_intR_iff p (Q0 p) r]
        exact (UnramifiedExtensions.norm_eq_one_of_pow hN0 hζ.pow_eq_one).le
      apply Subring.sum_mem
      intro j _
      apply Subring.mul_mem
      · apply Subring.subset_closure
        left
        exact ⟨⟨c j, mem_Obar_iff.2 (hc j)⟩, rfl⟩
      · apply Subring.pow_mem
        apply Subring.subset_closure
        right
        exact ⟨⟨ζ', hζi⟩, rfl⟩
end GlobalTheory.LKRes.ResSplit
