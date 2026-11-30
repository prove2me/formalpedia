-- Prove2me | solution 1 for UpperTheory.GalS.split_tame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:52:50.361104+00:00
-- url     : https://prove2.me/submissions/7cc2104d-962a-416c-81b1-963efe67a266

import Mathlib
import Definitions.hex_14.hex_d8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTame
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SemisimpleOfFin
import Theorems.hex_0a.hex_08.Thm_UpperTheory_GalS_semisimple_of_fin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne Module
open UpperTheory UpperTheory.GalS
namespace UpperTheory.GalS
theorem _root_.solution {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [CharZero K] [IsAlgClosed K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] {n t : ℕ} (I : Subgroup Γ) (Wd : Set Γ) (γ₀ : Γ) (h0 : γ₀ ∈ I)
    (hgen : (I : Set Γ) ⊆ closure ((Subgroup.closure (insert γ₀ Wd) : Subgroup Γ) : Set Γ))
    (ρ : Γ →* GL (Fin n) K) (hρ : Continuous fun g => (ρ g : Matrix (Fin n) (Fin n) K))
    (χ : Γ →* Kˣ) (hχ : Continuous fun g => (χ g : K)) (hfin : ∀ σ ∈ I, IsOfFinOrder (ρ σ))
    (hW : ∀ σ ∈ Wd, σ ∈ I ∧ (ρ σ : Matrix (Fin n) (Fin n) K).charpoly = (X - 1) ^ n ∧ χ σ = 1)
    (hm : (ρ γ₀ : Matrix (Fin n) (Fin n) K).charpoly.rootMultiplicity (χ γ₀ : K) = t) :
    ∃ U U' : Submodule K (Fin n → K), IsCompl U U' ∧ finrank K U' = t ∧ ∀ γ ∈ I,
      (∀ v ∈ U, (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v ∈ U) ∧
      ∀ v ∈ U', (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v = (χ γ : K) • v := by
  have hW1 : ∀ σ ∈ Wd, ρ σ = 1 := fun σ hσ => by
    obtain ⟨a, b, -⟩ := hW σ hσ
    have s := semisimple_of_fin (hfin σ a)
    have h1 : IsNilpotent (Matrix.toLin' (ρ σ : Matrix (Fin n) (Fin n) K) - algebraMap K (End K (Fin n → K)) 1) := ⟨n, by
      have := LinearMap.aeval_self_charpoly (Matrix.toLin' (ρ σ : Matrix (Fin n) (Fin n) K))
      rw [Matrix.charpoly_toLin', b] at this
      simpa using this⟩
    have h3 := sub_eq_zero.1 (End.eq_zero_of_isNilpotent_isSemisimple h1 (End.isSemisimple_sub_algebraMap_iff.2 s))
    apply Units.ext
    apply Matrix.toLin'.injective
    rw [h3]; simp [Module.End.one_eq_id]
  let f : End K (Fin n → K) := Matrix.toLin' (ρ γ₀ : Matrix (Fin n) (Fin n) K)
  let c : K := χ γ₀
  let d : End K (Fin n → K) := f - algebraMap K _ c
  have hs : f.IsSemisimple := semisimple_of_fin (hfin γ₀ h0)
  have hd : d.IsSemisimple := End.isSemisimple_sub_algebraMap_iff.2 hs
  have hdv : ∀ v, d v = (ρ γ₀ : Matrix (Fin n) (Fin n) K).mulVec v - c • v := fun v => by simp [d, f]

  let S : Subgroup Γ :=
    { carrier := {γ | ρ γ * ρ γ₀ = ρ γ₀ * ρ γ ∧ ∀ v, d v = 0 → (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v = (χ γ : K) • v}
      one_mem' := ⟨by simp, fun v _ => by simp⟩
      mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, mul_assoc, hb.1, ← mul_assoc, ha.1, mul_assoc], fun v hv => by
        rw [map_mul, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hb.2 v hv, Matrix.mulVec_smul, ha.2 v hv, smul_smul,
          Units.val_mul, mul_comm]⟩
      inv_mem' := fun {a} ha => ⟨by rw [map_inv]; exact (Commute.inv_left ha.1 : Commute _ _), fun v hv => by
        have e := congrArg ((ρ a⁻¹ : Matrix (Fin n) (Fin n) K).mulVec) (ha.2 v hv)
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec,
          Matrix.mulVec_smul] at e
        conv_rhs => rw [e, smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_smul]⟩ }
  have hcl : IsClosed (S : Set Γ) := by
    have e : (S : Set Γ) = {γ | (ρ γ : Matrix (Fin n) (Fin n) K) * ρ γ₀ = ρ γ₀ * ρ γ} ∩
        ⋂ v : {v // d v = 0}, {γ | (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v = (χ γ : K) • v.1} := by
      ext γ
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Subtype.forall, ← Units.val_mul, Units.val_inj]
      rfl
    rw [e]
    exact (isClosed_eq (hρ.matrix_mul continuous_const) (continuous_const.matrix_mul hρ)).inter
      (isClosed_iInter fun v => isClosed_eq (hρ.matrix_mulVec continuous_const) (hχ.smul continuous_const))
  have hI : ∀ γ ∈ I, γ ∈ S := fun γ hγ => by
    refine hcl.closure_subset (closure_mono ?_ (hgen hγ))
    refine (Subgroup.closure_le S).2 ?_
    rintro σ (rfl | hσ)
    · exact ⟨rfl, fun v hv => sub_eq_zero.1 ((hdv v).symm.trans hv)⟩
    · exact ⟨by rw [hW1 σ hσ]; simp, fun v _ => by rw [hW1 σ hσ, (hW σ hσ).2.2]; simp⟩
  have hk : LinearMap.ker d = f.eigenspace c := by
    ext v; rw [End.mem_eigenspace_iff, LinearMap.mem_ker, hdv, sub_eq_zero]; rfl
  refine ⟨LinearMap.range d, LinearMap.ker d, ?_, ?_, fun γ hγ => ⟨?_, fun v hv => (hI γ hγ).2 v hv⟩⟩
  · have hdj : Disjoint (LinearMap.range d) (LinearMap.ker d) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨u, rfl⟩ hu
      have : u ∈ d.maxGenEigenspace 0 := (End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simpa [pow_two] using hu⟩
      rw [hd.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, End.mem_eigenspace_iff] at this
      simpa using this
    exact ⟨hdj, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ (LinearMap.finrank_range_add_finrank_ker d).ge hdj)⟩
  · rw [hk, ← hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq,
      Matrix.charpoly_toLin']
    exact hm
  · rintro _ ⟨u, rfl⟩
    refine ⟨(ρ γ : Matrix (Fin n) (Fin n) K).mulVec u, ?_⟩
    rw [hdv, hdv, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul,
      ← Units.val_mul, (hI γ hγ).1]
end UpperTheory.GalS
