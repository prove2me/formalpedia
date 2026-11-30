-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.Comm.split_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:51:27.899224+00:00
-- url     : https://prove2.me/submissions/59eba6af-a322-4ca2-bb5c-ec74d9de95a9

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_19.hex_6d.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_le_add_of_ker
import Theorems.hex_c1.hex_47.Thm_DiscreteGroups_sglob_LConv_Comm_rs_comm
import Theorems.hex_f4.hex_7c.Thm_DiscreteGroups_sglob_LConv_Comm_comm_of_mem
import Theorems.hex_cc.hex_e9.Thm_DiscreteGroups_sglob_LConv_Comm_sub_finrank
import Theorems.hex_1a.hex_80.Thm_DiscreteGroups_sglob_LConv_Comm_finrank_map_pre_le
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
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.Comm
namespace DiscreteGroups.sglob.LConv.Comm
theorem _root_.solution (l t c n : ℕ) (IH : IHn l t c n) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (hn : finrank ℂ V = n) (a : Fin (l + 1) → Module.End ℂ V)
    (ha : ∀ i j, a i * a j = a j * a i) (μ : Fin (l + 1) → ℂ)
    (hμ : ∀ i, Module.End.HasEigenvalue (a i) (μ i)) (N : Fin (l + 1) → ℕ)
    (hN : ∀ i, IsCompl (LinearMap.ker ((a i - algebraMap ℂ (Module.End ℂ V) (μ i)) ^ N i))
      (LinearMap.range ((a i - algebraMap ℂ (Module.End ℂ V) (μ i)) ^ N i)) ∧ 1 ≤ N i)
    (hs : ∃ i, LinearMap.range ((a i - algebraMap ℂ (Module.End ℂ V) (μ i)) ^ N i) ≠ ⊥) :
    t * finrank ℂ (Algebra.adjoin ℂ (Set.range a)) ≤ n ^ 2 + c * n := by
  obtain ⟨i, hi⟩ := hs
  have hc := (hN i).1
  have hfA : (a i - algebraMap ℂ (Module.End ℂ V) (μ i)) ^ N i ∈ Algebra.adjoin ℂ (Set.range a) :=
    pow_mem (sub_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (Subalgebra.algebraMap_mem _ _)) _
  generalize hf : (a i - algebraMap ℂ (Module.End ℂ V) (μ i)) ^ N i = f at hc hi hfA
  have hxa : ∀ j, f * a j = a j * f := fun j => comm_of_mem a (a j) (fun k => ha k j) hfA
  have hKinv : ∀ j, ∀ v ∈ LinearMap.ker f, a j v ∈ LinearMap.ker f := by
    intro j v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have e : f (a j v) = a j (f v) := LinearMap.congr_fun (hxa j) v
    rw [e, hv, map_zero]
  have hRinv : ∀ j, ∀ v ∈ LinearMap.range f, a j v ∈ LinearMap.range f := by
    intro j v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
    have e : f (a j w) = a j (f w) := LinearMap.congr_fun (hxa j) w
    exact LinearMap.mem_range.2 ⟨a j w, e⟩
  have hKne : LinearMap.ker f ≠ ⊥ := by
    obtain ⟨v, hv⟩ := (hμ i).exists_hasEigenvector
    have hav : a i v = μ i • v := by
      first
      | exact hv.apply_eq_smul
      | exact Module.End.mem_eigenspace_iff.1 hv.1
    have hv0 : v ≠ 0 := by
      first
      | exact hv.2
      | exact hv.right
      | exact hv.ne_zero
    have hbv : (a i - algebraMap ℂ (Module.End ℂ V) (μ i)) v = 0 := by
      first
      | rw [LinearMap.sub_apply, Module.algebraMap_end_apply, hav, sub_self]
      | simp [hav]
    intro hK
    apply hv0
    have hvK : v ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, ← hf]
      obtain ⟨k, hk⟩ : ∃ k, N i = k + 1 := ⟨N i - 1, by have := (hN i).2; omega⟩
      rw [hk, pow_succ]
      show ((a i - algebraMap ℂ (Module.End ℂ V) (μ i)) ^ k)
        ((a i - algebraMap ℂ (Module.End ℂ V) (μ i)) v) = 0
      rw [hbv, map_zero]
    rw [hK] at hvK
    exact (Submodule.mem_bot ℂ).1 hvK
  have hsum := Submodule.finrank_add_eq_of_isCompl hc
  rw [hn] at hsum
  have hKpos : 0 < finrank ℂ (LinearMap.ker f) := by
    rcases Nat.eq_zero_or_pos (finrank ℂ (LinearMap.ker f)) with h | h
    · exact (hKne (by first | exact Submodule.finrank_eq_zero.1 h | exact finrank_eq_zero.1 h)).elim
    · exact h
  have hRpos : 0 < finrank ℂ (LinearMap.range f) := by
    rcases Nat.eq_zero_or_pos (finrank ℂ (LinearMap.range f)) with h | h
    · exact (hi (by first | exact Submodule.finrank_eq_zero.1 h | exact finrank_eq_zero.1 h)).elim
    · exact h
  have hK := IH _ (by omega) (LinearMap.ker f) rfl (fun j => rs _ (a j) (hKinv j))
    (rs_comm _ a ha hKinv)
  have hR := IH _ (by omega) (LinearMap.range f) rfl (fun j => rs _ (a j) (hRinv j))
    (rs_comm _ a ha hRinv)
  have h1 := finrank_le_add_of_ker (Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range a)))
    (pre (LinearMap.ker f)) (pre (LinearMap.range f)) (by
      intro x _ hx1 hx2
      apply LinearMap.ext; intro v
      have hv : v ∈ LinearMap.ker f ⊔ LinearMap.range f := by
        rw [hc.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨k, hk, r, hr, rfl⟩ := Submodule.mem_sup.1 hv
      have e1 := LinearMap.congr_fun hx1 ⟨k, hk⟩
      have e2 := LinearMap.congr_fun hx2 ⟨r, hr⟩
      change x k = 0 at e1
      change x r = 0 at e2
      rw [map_add, e1, e2, add_zero, LinearMap.zero_apply])
  have h2 := finrank_map_pre_le (LinearMap.ker f) a hKinv
  have h3 := finrank_map_pre_le (LinearMap.range f) a hRinv
  rw [sub_finrank] at h1
  have h4 := Nat.mul_le_mul_left t (le_trans h1 (Nat.add_le_add h2 h3))
  rw [← hsum]
  nlinarith [Nat.zero_le (finrank ℂ (LinearMap.ker f) * finrank ℂ (LinearMap.range f))]
end DiscreteGroups.sglob.LConv.Comm
