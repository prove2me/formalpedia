-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.sobApprox_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:23.482134+00:00
-- url     : https://prove2.me/submissions/622229c9-d81e-4575-9ca3-44cc4fe0cfa4

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Theorems.hex_7b.hex_71.Thm_Formalism_IndefR_Tow_SobPf_one_mem_KAt
import Theorems.hex_81.hex_44.Thm_Formalism_IndefR_Tow_SobPf_continuous_evP
import Theorems.hex_5f.hex_96.Thm_Formalism_IndefR_Tow_SobPf_exists_delta_list
import Theorems.hex_da.hex_ef.Thm_Formalism_IndefR_Tow_SobPf_exists_bound_list
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution (h8a : HaarExists) (h8b : PolyKernel) (h8c : AvgSmooth) (h8d : AvgKFin) (h6 : Cont1)
    (h8e : FoldBddK) : SobApprox := by
  intro n H _ _ _ G s π hs hπ w hw S hS ε hε
  obtain ⟨μ, hμ⟩ := h8a G s hs
  have hμ' := hμ
  obtain ⟨-, hae, -, -⟩ := hμ'
  have hπ1 : π 1 = 1 := hπ.1
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨δ, hδ, hδS⟩ := exists_delta_list S
    (fun l δ' => ∀ g ∈ Formalism.QuantumDeterminants.UH G, (∀ i j, ‖g i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ < δ') →
      ‖dL π l (π g w) - dL π l w‖ < ε / 2)
    (fun l hl => by
      obtain ⟨δ₀, hδ₀, h⟩ := h6 G s π hs hπ w hw l (hS l hl) (ε / 2) hε2
      exact ⟨δ₀, hδ₀, fun δ' _ hδ' g hg hgd => h g hg (fun i j => lt_of_lt_of_le (hgd i j) hδ')⟩)
  obtain ⟨B, hB0, hB⟩ := exists_bound_list S (KAt G s) (fun l k => ‖dL π l (π k w)‖)
    (fun l hl => h8e G s π hs hπ w hw l (hS l hl))
  set U : Set (Fin n → Fin n → ℂ) := {k | ∀ i j, ‖k i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ < δ} with hU
  have hUo : IsOpen U := by
    rw [hU]
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by fun_prop) continuous_const
  have hU1 : U ∈ 𝓝 (Matrix.of.symm (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    refine hUo.mem_nhds fun i j => ?_
    simpa using hδ
  set η : ℝ := ε / (4 * (B + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨q, hqi, hq1, hqn, hqU⟩ := h8b G s hs μ hμ U hU1 η hη0
  have hec : Continuous (evP q) := continuous_evP q
  obtain ⟨hsm, hfold⟩ := h8c G s π hs hπ μ hμ (evP q) hec w hw
  refine ⟨∫ k, evP q k • π (Matrix.of k) w ∂μ, hsm, h8d G s π hs hπ μ hμ q w, fun l hl => ?_⟩
  obtain ⟨hint, hcomm⟩ := hfold l (hS l hl)
  have hw1 : dL π l w = ∫ k, evP q k • dL π l w ∂μ := by
    rw [integral_smul_const, hq1, one_smul]
  rw [hcomm, hw1, ← integral_sub hint (hqi.smul_const _)]
  have hD : ∀ᵐ k ∂μ, ‖evP q k • dL π l (π (Matrix.of k) w) - evP q k • dL π l w‖ ≤
      ‖evP q k‖ * (ε / 2) + Uᶜ.indicator (fun k => ‖evP q k‖ * (2 * B)) k := by
    filter_upwards [hae] with k hk
    rw [← smul_sub, norm_smul]
    by_cases hkU : k ∈ U
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hkU), add_zero]
      have hlt : ‖dL π l (π (Matrix.of k) w) - dL π l w‖ < ε / 2 :=
        hδS l hl δ hδ le_rfl (Matrix.of k) hk.1 hkU
      exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
    · rw [Set.indicator_of_mem hkU]
      have h1 : ‖dL π l (π (Matrix.of k) w)‖ ≤ B := hB l hl (Matrix.of k) hk
      have h2 : ‖dL π l w‖ ≤ B := by
        have h := hB l hl 1 (one_mem_KAt G s)
        simp only [hπ1, one_apply_eq_self] at h
        exact h
      have h3 : ‖dL π l (π (Matrix.of k) w) - dL π l w‖ ≤ 2 * B := by
        calc _ ≤ ‖dL π l (π (Matrix.of k) w)‖ + ‖dL π l w‖ := norm_sub_le _ _
          _ ≤ 2 * B := by linarith
      have h4 : 0 ≤ ‖evP q k‖ * (ε / 2) := by positivity
      calc ‖evP q k‖ * ‖dL π l (π (Matrix.of k) w) - dL π l w‖ ≤ ‖evP q k‖ * (2 * B) :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ ≤ _ := by linarith
  have hmeasU : MeasurableSet Uᶜ := hUo.measurableSet.compl
  have hA : Integrable (fun k => ‖evP q k‖ * (ε / 2)) μ := hqi.norm.mul_const _
  have hC : Integrable (Uᶜ.indicator (fun k => ‖evP q k‖ * (2 * B))) μ :=
    (hqi.norm.mul_const _).indicator hmeasU
  have hsub : Integrable (fun k => evP q k • dL π l (π (Matrix.of k) w) - evP q k • dL π l w) μ :=
    hint.sub (hqi.smul_const _)
  have hηB : η * (2 * B) < ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ‖∫ k, (evP q k • dL π l (π (Matrix.of k) w) - evP q k • dL π l w) ∂μ‖
      ≤ ∫ k, ‖evP q k • dL π l (π (Matrix.of k) w) - evP q k • dL π l w‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ k, (‖evP q k‖ * (ε / 2) + Uᶜ.indicator (fun k => ‖evP q k‖ * (2 * B)) k) ∂μ :=
        integral_mono_ae hsub.norm (hA.add hC) hD
    _ = (∫ k, ‖evP q k‖ ∂μ) * (ε / 2) + (∫ k in Uᶜ, ‖evP q k‖ ∂μ) * (2 * B) := by
        rw [integral_add hA hC, integral_indicator hmeasU, integral_mul_const, integral_mul_const]
    _ ≤ 1 * (ε / 2) + η * (2 * B) :=
        add_le_add (mul_le_mul_of_nonneg_right hqn hε2.le)
          (mul_le_mul_of_nonneg_right hqU.le (by linarith))
    _ < ε := by linarith
end Formalism.IndefR.Tow.SobPf
