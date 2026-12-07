-- Prove2me | solution 2 for DiscreteGroups.sglob.DzType.lKondo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:47.262721+00:00
-- url     : https://prove2.me/submissions/3646adfa-1bd0-4aef-a9a0-4901498a353d

import Mathlib
import Definitions.hex_fd.hex_ba.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKLink
import Definitions.hex_79.hex_23.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKName
import Definitions.hex_50.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_OrbitOfAgree
import Definitions.hex_46.hex_ed.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKSchur
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterProps
import Definitions.hex_10.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_GeneralLinearFunctionExtendZeroEndPropertiesStatement
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_8f.hex_a6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKondo
import Theorems.hex_fe.hex_4b.Thm_DiscreteGroups_sglob_DzType_Kon_aC_eq_gs
import Theorems.hex_de.hex_62.Thm_DiscreteGroups_sglob_DzType_Kon_central_scalar
import Theorems.hex_a9.hex_f4.Thm_DiscreteGroups_sglob_DzType_Kon_ipGL_psi_trace
import Theorems.hex_0b.hex_41.Thm_DiscreteGroups_sglob_DzType_Kon_named_family
import Theorems.hex_fd.hex_a8.Thm_DiscreteGroups_sglob_DzType_Kon_orbit_of_agree
import Theorems.hex_f0.hex_09.Thm_DiscreteGroups_sglob_DzType_Kon_simple_of_isIrr
import Theorems.hex_d5.hex_a9.Thm_DiscreteGroups_sglob_DzType_Kon_trace_eq_nextCoeff
import Theorems.hex_2f.hex_52.Thm_Formalism_FrobeniusOrbits_Group_cast_eq_one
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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_76.hex_d0.Thm_GlobalTheory_BadShare_ZCalc_character_inv
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_74.hex_b2.Thm_GlobalTheory_GLm_MirStep_E_coe
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_1d.hex_1f.Thm_GlobalTheory_PeriodDvd_val_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6c.hex_4c.Thm_GlobalTheory_T_generalLinearFunctionExtendZeroEnd_properties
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
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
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
attribute [local simp] GlobalTheory.GLm.MirStep.E_coe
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
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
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
open Polynomial GlobalTheory.CuspGL GlobalTheory.GLq GlobalTheory.Published
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
open Kon
set_option linter.style.haveILetI false
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution : LKondo := by
  intro g _ n hn2 hbig K _ _ hK ψ₀ hψ₀
  classical
  have hgp : g.Prime := Fact.out
  have hn0 : 0 < n := by omega
  have hKpos : 0 < Nat.card K := by rw [hK]; exact pow_pos hgp.pos _
  have : Finite K := Nat.finite_of_card_ne_zero hKpos.ne'
  let _ : Fintype K := Fintype.ofFinite K
  have : FiniteDimensional (ZMod g) K := Module.Finite.of_finite
  have hcard : Fintype.card K = g ^ n := by rw [← Nat.card_eq_fintype_card, hK]
  have hfr : Module.finrank (ZMod g) K = n := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod g) (V := K)
    rw [ZMod.card, hcard] at h1
    exact (Nat.pow_right_injective hgp.two_le h1).symm
  obtain ⟨θ₀, hθ₀, ι, kOf, hlink, τE, hτe, hτ1, hτ2, hex⟩ := named_family g n hn0 K hfr
  have hN : 0 < g ^ n - 1 := by have := Nat.one_lt_pow hn0.ne' hgp.one_lt; omega
  have hD0 : (∏ i ∈ Finset.Ico 1 n, ((g : ℂ) ^ i - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hi1 := (Finset.mem_Ico.1 hi).1
    have h1 : ((g ^ i : ℕ) : ℂ) ≠ 1 := by
      rw [Ne, Nat.cast_eq_one]; exact (Nat.one_lt_pow (by omega) hgp.one_lt).ne'
    rw [sub_ne_zero]; exact_mod_cast h1
  have hGL : glCard (ZMod g) n ≠ 0 := by unfold glCard; exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hNc : ((g ^ n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hε : ((-1 : ℂ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  refine ⟨(-1) ^ (n - 1) * glCard (ZMod g) n / (((g ^ n - 1 : ℕ) : ℂ) * ∏ i ∈ Finset.Ico 1 n, ((g : ℂ) ^ i - 1)),
    div_ne_zero (mul_ne_zero hε hGL) (mul_ne_zero hNc hD0), ?_⟩
  intro θ hθ τ hτ hf
  have hname : ∀ x, τ.character x = τE θ x := by
    obtain ⟨θ', hθ', heq⟩ := hex τ.character hτ
    obtain ⟨i, hi, hii⟩ := orbit_of_agree hn2 hbig hK θ θ' hθ (fun z hz => by
      obtain ⟨y, hy, hzy⟩ := hz
      have e1 := hf y hy z hzy
      have e2 := (hτ1 θ' hθ').2.2 y hy z hzy
      rw [heq] at e1
      show fo g n θ z = fo g n θ' z
      exact mul_left_cancel₀ hε (e1.symm.trans e2))
    have h3 : τE θ = τE θ' := (hτ2 θ θ' hθ hθ').2 ⟨i, hi, hii⟩
    intro x; rw [heq, ← h3]
  have hsimple := simple_of_isIrr τ hτ.2.1
  let fψ : Gn g n → ℂ := fun y => ((ψ₀ (Matrix.trace (y : Mt g n)) : Circle) : ℂ)
  have hfcl : ∀ x y : Gn g n, fψ (y * x * y⁻¹) = fψ x := by
    intro x y
    simp only [fψ, Units.val_mul]
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨c, hc1, hc2⟩ := central_scalar τ fψ hfcl
  have hdim : (Module.finrank ℂ τ : ℂ) = ∏ i ∈ Finset.Ico 1 n, ((g : ℂ) ^ i - 1) := by
    rw [← FDRep.char_one, hname, (hτ1 θ hθ).2.1]
  have hip := ipGL_psi_trace (F := ZMod g) (Fin n → ZMod g) (by rw [Module.finrank_fin_fun]; exact hn0) θ₀ hθ₀
    (kOf θ) (fun a => ((ψ₀ a : Circle) : ℂ))
  rw [Module.finrank_fin_fun] at hip
  rw [(GlobalTheory.T.generalLinearFunctionExtendZeroEnd_properties (ZMod g) n (fun _ => 0)).2.2.1, finsum_eq_sum_of_fintype] at hip
  have e : ∀ y : Gn g n, fψ y * τ.character y⁻¹ =
      star (psi (rootSum θ₀ (kOf θ)) (Fin n → ZMod g) (Matrix.toLin' (y : Mt g n)) *
        star ((ψ₀ (-(LinearMap.charpoly (Matrix.toLin' (y : Mt g n))).nextCoeff) : Circle) : ℂ)) * (-1) ^ (n - 1) := by
    intro y
    rw [GlobalTheory.BadShare.ZCalc.character_inv, hname, hτe, ← trace_eq_nextCoeff hn0]
    simp only [fψ, starRingEnd_apply, star_mul', star_pow, star_neg, star_one, star_star]
    ring
  have hsum : ∑ y : Gn g n, fψ y * τ.character y⁻¹ =
      (-1) ^ (n - 1) * glCard (ZMod g) n * aC n θ₀ (hT n fun a => ((ψ₀ a : Circle) : ℂ)) (kOf θ) := by
    rw [Finset.sum_congr rfl (fun y _ => e y), ← Finset.sum_mul, ← star_sum]
    rw [show (∑ y : Gn g n, psi (rootSum θ₀ (kOf θ)) (Fin n → ZMod g) (Matrix.toLin' (y : Mt g n)) *
        star ((ψ₀ (-(LinearMap.charpoly (Matrix.toLin' (y : Mt g n))).nextCoeff) : Circle) : ℂ)) =
        glCard (ZMod g) n * star (aC n θ₀ (hT n fun a => ((ψ₀ a : Circle) : ℂ)) (kOf θ)) from hip]
    rw [star_mul', star_star, glCard, star_natCast]
    ring
  have hgs := aC_eq_gs hn0 hK θ₀ ι θ (kOf θ) (hlink θ) ψ₀
  rw [hdim, hsum, hgs] at hc2
  have hcval : c = (-1) ^ (n - 1) * glCard (ZMod g) n /
      (((g ^ n - 1 : ℕ) : ℂ) * ∏ i ∈ Finset.Ico 1 n, ((g : ℂ) ^ i - 1)) * gs ψ₀ θ⁻¹ := by
    unfold gs
    have h4 : c = (c * ∏ i ∈ Finset.Ico 1 n, ((g : ℂ) ^ i - 1)) / ∏ i ∈ Finset.Ico 1 n, ((g : ℂ) ^ i - 1) := by
      field_simp
    rw [h4, hc2]
    field_simp
  intro v
  rw [finsum_eq_sum_of_fintype]
  exact (hc1 v).trans (by rw [hcval])
end DiscreteGroups.sglob.DzType
