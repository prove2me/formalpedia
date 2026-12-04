-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:09:24.603943+00:00
-- url     : https://prove2.me/submissions/57cc97ee-50ab-44c2-9923-f139a63f3375

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_af.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexFiniteNonzero
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Definitions.hex_fa.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexAStable
import Definitions.hex_49.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBStable
import Theorems.hex_a6.hex_25.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_frame_indep
import Theorems.hex_8a.hex_63.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tri_exists
import Theorems.hex_67.hex_57.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_coef_unique
import Theorems.hex_e5.hex_91.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_zhat_conj
import Theorems.hex_7d.hex_d9.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_zhatOM_eq
import Theorems.hex_aa.hex_f0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sgnM_sq
import Theorems.hex_ec.hex_77.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_sgn
import Theorems.hex_b7.hex_40.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_conjT
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_61.hex_b2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_det
import Theorems.hex_7e.hex_0c.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_inv
import Theorems.hex_97.hex_16.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_mul
import Theorems.hex_21.hex_a0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_det
import Theorems.hex_64.hex_80.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_inv
import Theorems.hex_4c.hex_0d.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (D : D7) (u u' : D.what₂.Word)
    (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
    (δ : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, (D.s.atP p).Fp)
    (M : ∀ p : Formalism.MainNotions.S.LocalSplitGroups.PlF D, Formalism.MainNotions.S.Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) :
    BinSt D u u' F0 what₂ δ M := by
  intro hSt _hyps _hag t w F' L U _hrel _hgen hN hG
  obtain ⟨_, _, hL, hU, hZ⟩ := hN
  rw [zhatOM_eq] at hZ
  change Zhat F0 F'.fl * sgnM D.R.rS = L * ptMat w * U at hZ
  obtain ⟨h1, hmul, hinv⟩ := hSt D.host.E (D.R.rS + 1) (ptMat w)
  have hLu : IsUnit L.det := by rw [lo_det hL]; exact isUnit_one
  have hUu : IsUnit U.det := by rw [up_det hU]; exact isUnit_one
  have hind : LinearIndependent D.host.E F0.fvec := by
    by_cases hT : ((Tu D u : ℕ) : D.host.E) = 0
    · have hG' : Gflag F0 F'.fl ≠ 0 := hG
      unfold Gflag at hG'
      simp only [hT, zero_mul, sub_zero] at hG'
      have hD : (Zhat F0 F'.fl).det ≠ 0 := by
        intro h0
        apply hG'
        have e : Dl F0 F'.fl (D.R.rS + 1) = 0 := by
          unfold Dl leadMinorE
          rw [dif_pos le_rfl]
          exact h0
        rw [e, zero_mul]
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      by_contra hgi
      apply hD
      rw [← Matrix.exists_vecMul_eq_zero_iff]
      refine ⟨fun a => star (g a), fun h => hgi (by simpa using congrFun h i), ?_⟩
      funext b
      have := congrArg (fun v => (VS D).hT v (F'.fl.fvec b)) hg
      simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
        starRingEnd_apply, map_zero, LinearMap.zero_apply] at this
      simpa [Matrix.vecMul, dotProduct, Zhat, brS] using this
    · exact frame_indep F0 hT
  intro x hx
  have hx' : x ∈ Subgroup.closure (stabAutSet D u u' F0 what₂ t F' L) := hx
  clear hx
  induction hx' using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨s, ⟨hs0, hs1⟩, uu, hu, hau⟩ := ha
    obtain ⟨hiso, hf1, hf2⟩ := hs0
    obtain ⟨_, g1, g2⟩ := hs1
    obtain ⟨uu0, huu0, hu0⟩ := tri_exists F0 s hf1 hf2
    have heq : uu = uu0 := coef_unique hind (fun b => s (F0.fvec b)) uu uu0 hu hu0
    subst heq
    obtain ⟨vv, hvv, hv⟩ := tri_exists F'.fl s g1 g2
    have hZc := zhat_conj F0 F'.fl s (fun x y => hiso.1 x y) uu vv hu hv
    have hW : ptMat w = L⁻¹ * (Zhat F0 F'.fl * sgnM D.R.rS) * U⁻¹ := by
      rw [hZ]
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hLu, Matrix.mul_nonsing_inv _ hUu, Matrix.mul_one]
    refine ⟨?_, U * (sgnM D.R.rS * vv * sgnM D.R.rS) * U⁻¹, up_mul (up_mul hU (up_sgn hvv)) (up_inv hU), ?_⟩
    · rw [hau]
      exact lo_mul (lo_mul (lo_inv hL) (lo_conjT huu0)) hL
    · rw [hau, hW]
      have hS := sgnM_sq (K := D.host.E) (r := D.R.rS)
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ hLu, Matrix.nonsing_inv_mul_cancel_left _ _ hUu,
        ← Matrix.mul_assoc (sgnM D.R.rS) (sgnM D.R.rS), hS, Matrix.one_mul,
        ← Matrix.mul_assoc (Zhat F0 F'.fl) vv, ← Matrix.mul_assoc uu.conjTranspose (Zhat F0 F'.fl * vv),
        ← Matrix.mul_assoc uu.conjTranspose (Zhat F0 F'.fl), ← hZc]
  | one => exact h1
  | mul a b _ _ ha hb => exact hmul a ha b hb
  | inv a _ ha => exact hinv a ha
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
