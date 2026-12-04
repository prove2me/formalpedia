-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.lFE_of_fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:05.510217+00:00
-- url     : https://prove2.me/submissions/8cec0c39-ae6f-47c7-b3f0-2d981ad2d29a

import Mathlib
import Definitions.hex_d4.hex_fc.Def_Development_DiscreteGroups_GlobalIrreducibility_RowFixConj
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_de.hex_80.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeIter
import Theorems.hex_b7.hex_8d.Thm_DiscreteGroups_sglob_DzFe_colFix_conj
import Theorems.hex_8b.hex_02.Thm_DiscreteGroups_sglob_DzFe_cyc_pow_eq_one
import Theorems.hex_c0.hex_81.Thm_DiscreteGroups_sglob_DzFe_longElt_corner_eq_cyc
import Theorems.hex_9b.hex_9a.Thm_DiscreteGroups_sglob_DzFe_rowFix_conj
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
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
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_GLq_Opp_step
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
noncomputable section
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL GlobalTheory.LocLanglands Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution : FunctionalEquationAtIndex → DzType.LFE := by
  intro hfe g _ m ψ₀ hψ τ hτ γ hγ l hl x hx
  have hfix : ∀ k, ∀ h : Gn g (m + 1),
      (∃ b : GL (Fin m) (ZMod g), (∀ i j : Fin m, i < j → (b : Matrix (Fin m) (Fin m) (ZMod g)) i j = 0) ∧
        corner b = cyc g (m + 1) ^ k * h * (cyc g (m + 1) ^ k)⁻¹) →
      τ.ρ h (τ.ρ (cyc g (m + 1) ^ k)⁻¹ x) = τ.ρ (cyc g (m + 1) ^ k)⁻¹ x := by
    rintro k h ⟨b, hb, hcb⟩
    have e : h * (cyc g (m + 1) ^ k)⁻¹ =
        (cyc g (m + 1) ^ k)⁻¹ * (cyc g (m + 1) ^ k * h * (cyc g (m + 1) ^ k)⁻¹) := by group
    calc τ.ρ h (τ.ρ (cyc g (m + 1) ^ k)⁻¹ x) = τ.ρ (h * (cyc g (m + 1) ^ k)⁻¹) x := by rw [map_mul]; rfl
      _ = τ.ρ ((cyc g (m + 1) ^ k)⁻¹ * corner b) x := by rw [e, ← hcb]
      _ = τ.ρ (cyc g (m + 1) ^ k)⁻¹ (τ.ρ (corner b) x) := by rw [map_mul]; rfl
      _ = τ.ρ (cyc g (m + 1) ^ k)⁻¹ x := by rw [hx b hb]
  have step : ∀ t, t < m → γ * l (τ.ρ (cyc g (m + 1) ^ t)⁻¹ x) =
      (g : ℂ) ^ ((m + 1) * m / 2 + (t + 1)) * l (τ.ρ (cyc g (m + 1) ^ (t + 1))⁻¹ x) := by
    intro t ht
    have hv : τ.ρ (cyc g (m + 1))⁻¹ (τ.ρ (cyc g (m + 1) ^ t)⁻¹ x) = τ.ρ (cyc g (m + 1) ^ (t + 1))⁻¹ x := by
      rw [pow_succ, _root_.mul_inv_rev, map_mul]; rfl
    have := hfe g m ψ₀ hψ τ hτ γ hγ l hl (m - 1 - t) (by omega) (τ.ρ (cyc g (m + 1) ^ t)⁻¹ x)
      (fun h hh => hfix t h (colFix_conj ht h hh)) (fun h hh => hfix t h (rowFix_conj ht h hh))
    rw [this, hv, show (m + 1) * m / 2 + m - (m - 1 - t) = (m + 1) * m / 2 + (t + 1) by omega]
  have key : ∀ t, t ≤ m → γ ^ t * l x =
      (g : ℂ) ^ (t * ((m + 1) * m / 2) + t * (t + 1) / 2) * l (τ.ρ (cyc g (m + 1) ^ t)⁻¹ x) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      have h2 : (t + 1) * (t + 1 + 1) / 2 = t * (t + 1) / 2 + (t + 1) := by
        rw [show (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) by ring,
          Nat.add_mul_div_left _ _ (by norm_num)]
      have hE : t * ((m + 1) * m / 2) + t * (t + 1) / 2 + ((m + 1) * m / 2 + (t + 1)) =
          (t + 1) * ((m + 1) * m / 2) + (t + 1) * (t + 1 + 1) / 2 := by
        rw [h2]; ring
      calc γ ^ (t + 1) * l x = γ * (γ ^ t * l x) := by ring
        _ = γ * ((g : ℂ) ^ (t * ((m + 1) * m / 2) + t * (t + 1) / 2) * l (τ.ρ (cyc g (m + 1) ^ t)⁻¹ x)) := by
            rw [ih]
        _ = (g : ℂ) ^ (t * ((m + 1) * m / 2) + t * (t + 1) / 2) * (γ * l (τ.ρ (cyc g (m + 1) ^ t)⁻¹ x)) := by
            ring
        _ = (g : ℂ) ^ (t * ((m + 1) * m / 2) + t * (t + 1) / 2) *
            ((g : ℂ) ^ ((m + 1) * m / 2 + (t + 1)) * l (τ.ρ (cyc g (m + 1) ^ (t + 1))⁻¹ x)) := by
            rw [step t (by omega)]
        _ = _ := by rw [← mul_assoc, ← pow_add, hE]
  have hcm : (cyc g (m + 1) ^ m)⁻¹ = cyc g (m + 1) := by
    have h1 := cyc_pow_eq_one (g := g) m
    rw [pow_succ] at h1
    exact inv_eq_of_mul_eq_one_right h1
  have hfin := key m le_rfl
  rw [hcm] at hfin
  have hexp : m * (m + 1) ^ 2 / 2 = m * ((m + 1) * m / 2) + m * (m + 1) / 2 := by
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self m
    have h1 : (m + 1) * m / 2 = r := by rw [mul_comm, hr]; omega
    have h2 : m * (m + 1) / 2 = r := by rw [hr]; omega
    have h3 : m * (m + 1) ^ 2 / 2 = r * (m + 1) := by
      rw [show m * (m + 1) ^ 2 = 2 * (r * (m + 1)) by
        rw [show m * (m + 1) ^ 2 = m * (m + 1) * (m + 1) by ring, hr]; ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [h1, h2, h3]; ring
  rw [longElt_corner_eq_cyc, hfin, hexp]
end DiscreteGroups.sglob.DzFe
