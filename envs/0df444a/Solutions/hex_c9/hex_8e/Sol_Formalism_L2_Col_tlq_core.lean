-- Prove2me | solution 1 for Formalism.L2.Col.tlq_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:18:23.000626+00:00
-- url     : https://prove2.me/submissions/ac659960-4d04-4e23-984d-c0456ff45160

import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Theorems.hex_d0.hex_66.Thm_Formalism_L2_Col_tlq_vec
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_86.hex_24.Thm_Formalism_L2_Ker_IntOff_add
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_29.hex_1d.Thm_Formalism_L2_Ker_LLz_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_77.hex_1d.Thm_Formalism_L2_Ker_TorS_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_2d.Thm_Formalism_SLP_P_transfer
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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


section
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section FtY
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
end FtY
section Core
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Core
section Core2
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
private theorem intAt_q_pow (k : ℕ) : IntAt P ((q : E) ^ k) :=
  ⟨((q : ℕ) : 𝓞 E) ^ k, 1, (Ideal.ne_top_iff_one _).mp P.isPrime.ne_top, by simp⟩
end Core2
section Core3
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Core3
section K1
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
end K1
section GlobalTheory
variable {κ : Type} [CommRing κ]
end GlobalTheory
section RedBlk
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end RedBlk
section Gen2
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
end Gen2
end Formalism.L2.Col
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) {n' N M cc : ℕ} (hN : 1 ≤ N) (hMc : 3 * M + 1 ≤ cc)
    (Φ : HomE E n' ((N - 1) + 0) → K) (hΦs : ∀ x, Φ x ≠ 0 → ∀ s l, IntAt P (x (Pi.single s 1) l))
    (hΦr : ∀ x x', (∀ s l, IntAt P (x (Pi.single s 1) l)) → (∀ s l, IntAt P (x' (Pi.single s 1) l)) → redMQ P x = redMQ P x' → Φ x = Φ x')
    (T : (Sp E n' →ₗ[E] E) → K) (hTs : ∀ η, T η ≠ 0 → ∀ i, IntAt P ((q : E) ^ M * η (Pi.single i 1)))
    (hTp : ∀ η δ, (∀ i, IntAt P (((q : E) ^ (2 * M))⁻¹ * δ (Pi.single i 1))) → T (η + δ) = T η)
    (g : Sp E N ≃ₗ[E] Sp E N) (hg : IsKOneType P q cc g) (hg' : IsKOneType P q cc g.symm)
    (κ : Sp E ((N - 1) + 0) ≃ₗ[E] Sp E ((N - 1) + 0)) (hκ : κ ∈ GLint E ((N - 1) + 0) P)
    (hκr : ∀ v ∈ stdAt E ((N - 1) + 0) P, redV P (κ v) =
      (Matrix.of fun (i j : Fin ((N - 1) + 0)) => redP P (g (Pi.single ⟨j.1, by omega⟩ 1) ⟨i.1, by omega⟩)).mulVec (redV P v))
    (z : HomE E n' N) :
    Φ (prXpG E N ∘ₗ g.toLinearMap ∘ₗ z) * T (atNL E N (N - 1) ∘ₗ g.toLinearMap ∘ₗ z) =
      Φ (κ.toLinearMap ∘ₗ prXpG E N ∘ₗ z) * T (atNL E N (N - 1) ∘ₗ z) := by
  classical
  have hL : N - 1 < N := by omega
  have hat : ∀ (w : HomE E n' N) (s : Fin n'),
      (atNL E N (N - 1) ∘ₗ w) (Pi.single s 1) = w (Pi.single s 1) ⟨N - 1, hL⟩ := by
    intro w s; simp [atNL, hL]
  have transfer : ∀ (h : Sp E N ≃ₗ[E] Sp E N), IsKOneType P q cc h → ∀ w : HomE E n' N,
      (∀ (s : Fin n') (i : Fin N), i.1 < N - 1 → IntAt P (w (Pi.single s 1) i)) →
      (∀ s, IntAt P ((q : E) ^ M * w (Pi.single s 1) ⟨N - 1, hL⟩)) →
      (∀ (s : Fin n') (i : Fin N), i.1 < N - 1 → IntAt P (h (w (Pi.single s 1)) i) ∧
          redP P (h (w (Pi.single s 1)) i) = ∑ j : Fin (N - 1),
            redP P (h (Pi.single ⟨j.1, by omega⟩ 1) i) * redP P (w (Pi.single s 1) ⟨j.1, by omega⟩)) ∧
      (∀ s, IntAt P ((q : E) ^ M * h (w (Pi.single s 1)) ⟨N - 1, hL⟩)) := by
    intro h hh w hw1 hw2
    refine ⟨fun s i hi => (tlq_vec hq hq0 hN hMc hh (w (Pi.single s 1)) (hw1 s) (hw2 s)).1 i hi, fun s => ?_⟩
    have hb := (tlq_vec hq hq0 hN hMc hh (w (Pi.single s 1)) (hw1 s) (hw2 s)).2
    have h2 : (q : E) ^ (2 * M) ≠ 0 := pow_ne_zero _ hq0
    have e : (q : E) ^ M * h (w (Pi.single s 1)) ⟨N - 1, hL⟩ = (q : E) ^ M * w (Pi.single s 1) ⟨N - 1, hL⟩ +
        (q : E) ^ (3 * M) * (((q : E) ^ (2 * M))⁻¹ *
          (h (w (Pi.single s 1)) ⟨N - 1, hL⟩ - w (Pi.single s 1) ⟨N - 1, hL⟩)) := by
      rw [show 3 * M = M + 2 * M by ring, pow_add]
      calc _ = (q : E) ^ M * w (Pi.single s 1) ⟨N - 1, hL⟩ + (q : E) ^ M * ((q : E) ^ (2 * M) * ((q : E) ^ (2 * M))⁻¹) *
            (h (w (Pi.single s 1)) ⟨N - 1, hL⟩ - w (Pi.single s 1) ⟨N - 1, hL⟩) := by
            rw [mul_inv_cancel₀ h2]; ring
        _ = _ := by ring
    rw [e]
    exact IntAt.add (hw2 s) (IntAt.mul (intAt_q_pow _) hb)
  by_cases hgood : (∀ (s : Fin n') (i : Fin N), i.1 < N - 1 → IntAt P (z (Pi.single s 1) i)) ∧
      ∀ s, IntAt P ((q : E) ^ M * z (Pi.single s 1) ⟨N - 1, hL⟩)
  · obtain ⟨hz1, hz2⟩ := hgood
    have htr := transfer g hg z hz1 hz2
    have hxs : ∀ s, prXpG E N (z (Pi.single s 1)) ∈ stdAt E ((N - 1) + 0) P := by
      intro s
      rw [ciMem_stdAt]
      intro l'
      exact hz1 s ⟨l'.1, by omega⟩ (by show l'.1 < N - 1; omega)
    have hT : T (atNL E N (N - 1) ∘ₗ g.toLinearMap ∘ₗ z) = T (atNL E N (N - 1) ∘ₗ z) := by
      have hδ : ∀ i, IntAt P (((q : E) ^ (2 * M))⁻¹ *
          (atNL E N (N - 1) ∘ₗ g.toLinearMap ∘ₗ z - atNL E N (N - 1) ∘ₗ z) (Pi.single i 1)) := by
        intro i
        rw [LinearMap.sub_apply, hat, hat]
        exact (tlq_vec hq hq0 hN hMc hg (z (Pi.single i 1)) (hz1 i) (hz2 i)).2
      have h3 := hTp (atNL E N (N - 1) ∘ₗ z) _ hδ
      rw [show atNL E N (N - 1) ∘ₗ z + (atNL E N (N - 1) ∘ₗ g.toLinearMap ∘ₗ z - atNL E N (N - 1) ∘ₗ z) =
        atNL E N (N - 1) ∘ₗ g.toLinearMap ∘ₗ z by abel] at h3
      exact h3
    have hΦ : Φ (prXpG E N ∘ₗ g.toLinearMap ∘ₗ z) = Φ (κ.toLinearMap ∘ₗ prXpG E N ∘ₗ z) := by
      apply hΦr
      · intro s l
        exact (htr.1 s ⟨l.1, by omega⟩ (by show l.1 < N - 1; omega)).1
      · intro s l
        exact (ciMem_stdAt P _).mp ((hκ _).mpr (hxs s)) l
      · ext l s
        have h1 := (htr.1 s ⟨l.1, by omega⟩ (by show l.1 < N - 1; omega)).2
        have h2 := congrFun (hκr _ (hxs s)) l
        exact h1.trans h2.symm
    rw [hΦ, hT]
  · have hR : Φ (κ.toLinearMap ∘ₗ prXpG E N ∘ₗ z) * T (atNL E N (N - 1) ∘ₗ z) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
      apply hgood
      refine ⟨fun s i hi => ?_, fun s => ?_⟩
      · have hint := hΦs _ h1 s
        have hk : κ (prXpG E N (z (Pi.single s 1))) ∈ stdAt E ((N - 1) + 0) P := (ciMem_stdAt P _).mpr hint
        exact (ciMem_stdAt P _).mp ((hκ _).mp hk) ⟨i.1, by omega⟩
      · have h4 := hTs _ h2 s
        rw [hat] at h4
        exact h4
    have hLz : Φ (prXpG E N ∘ₗ g.toLinearMap ∘ₗ z) * T (atNL E N (N - 1) ∘ₗ g.toLinearMap ∘ₗ z) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
      apply hgood
      have hw1 : ∀ (s : Fin n') (i : Fin N), i.1 < N - 1 → IntAt P ((g.toLinearMap ∘ₗ z) (Pi.single s 1) i) := by
        intro s i hi
        exact hΦs _ h1 s ⟨i.1, by omega⟩
      have hw2 : ∀ s, IntAt P ((q : E) ^ M * (g.toLinearMap ∘ₗ z) (Pi.single s 1) ⟨N - 1, hL⟩) := by
        intro s
        have h4 := hTs _ h2 s
        rw [hat] at h4
        exact h4
      have htr := transfer g.symm hg' (g.toLinearMap ∘ₗ z) hw1 hw2
      refine ⟨fun s i hi => ?_, fun s => ?_⟩
      · have h5 := (htr.1 s i hi).1
        simpa using h5
      · have h5 := htr.2 s
        simpa using h5
    rw [hR, hLz]
end Formalism.L2.Col
