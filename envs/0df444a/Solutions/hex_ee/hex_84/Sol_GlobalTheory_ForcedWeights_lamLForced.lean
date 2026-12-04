-- Prove2me | solution 1 for GlobalTheory.ForcedWeights.lamLForced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:52:37.095755+00:00
-- url     : https://prove2.me/submissions/3559902c-44eb-4007-9266-f4225e7d4755

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_9d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamGeoEqFormula
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Theorems.hex_5e.hex_8e.Thm_GlobalTheory_ForcedWeights_v_strictAnti
import Theorems.hex_dc.hex_df.Thm_GlobalTheory_ForcedWeights_eb
import Theorems.hex_0c.hex_2c.Thm_GlobalTheory_ForcedWeights_b_strictMono
import Theorems.hex_7a.hex_1b.Thm_GlobalTheory_ForcedWeights_negb_lt_v
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d1.hex_47.Thm_Formalism_L2_Col_RowPar_gap_be
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f4.hex_21.Thm_GlobalTheory_LowestKType_thetaSide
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ForcedWeights
namespace GlobalTheory.ForcedWeights
theorem _root_.solution (D : D7) : Bridge.LamLForced D := by
  intro j hj1 hjm τ
  have h : ∃ lam : DomWeight (D.sp.V j).rank, Bridge.IsLamPrime (D := D) lam j τ := by
    have hk := D.R.m_add_three_le_k
    have hm := D.R.two_le_m
    have hj : j - 1 < D.R.m := by omega
    obtain ⟨e, he⟩ := (D.hc τ).e_int ⟨j - 1, hj⟩
    choose v hv using (D.hc τ).v_int
    choose b hb using (D.hc τ).b_int
    let W : IndefiniteWeightData.WeightData :=
      { k := D.R.k, m := D.R.m, t := D.R.t, j := j, e := e
        v := fun n => if h : n - 2 < D.R.k - 1 then v ⟨n - 2, h⟩ else 0
        b := fun n => if h : n - 1 < D.R.m then b ⟨n - 1, h⟩ else 0 }
    have hWv : ∀ (n : ℕ) (h : n - 2 < D.R.k - 1), (W.v n : ℚ) = (D.hc τ).v ⟨n - 2, h⟩ := by
      intro n h
      simp only [W, dif_pos h, hv]
    have hWb : ∀ (n : ℕ) (h : n - 1 < D.R.m), (W.b n : ℚ) = (D.hc τ).b ⟨n - 1, h⟩ := by
      intro n h
      simp only [W, dif_pos h, hb]
    have hWe : (W.e : ℚ) = (D.hc τ).e ⟨j - 1, hj⟩ := he.symm
    have ht : (0 : ℚ) ≤ D.R.t := by positivity
    have hg : W.GapHyp := by
      refine ⟨?_, fun hlt => ?_⟩
      · rw [hWe, hWb W.j hj]
        exact (D.hc τ).gap_be _
      · have hlt' : j < D.R.m := hlt
        rw [hWe, hWb (W.j + 1) hlt']
        have := eb (D.hc τ) (i := ⟨j - 1, hj⟩) (j := ⟨j, hlt'⟩) (by rw [Fin.lt_def]; simp only; omega)
        change ((D.R.t : ℚ) + 3) / 2 ≤ (D.hc τ).b ⟨j, hlt'⟩ - _
        linarith
    have hH : W.Hyp := by
      refine ⟨show 1 ≤ D.R.k by omega, hj1, hjm, ?_, D.R.t_odd, ?_, ?_, fun hlt => ?_⟩
      · obtain ⟨a, ha⟩ := D.R.k_even
        obtain ⟨b, hb⟩ := D.R.m_even
        exact ⟨a + b - 1, show D.R.k + D.R.m - 1 = _ by omega⟩
      · intro i hi1 hir
        have hir' : i < D.R.k + D.R.m - 1 := hir
        have hWk : W.k = D.R.k := rfl
        rw [← Int.cast_lt (R := ℚ)]
        unfold IndefiniteWeightData.WeightData.lam
        rw [hWk]
        split_ifs with h1 h2 h2
        · rw [hWv _ (by omega), hWv _ (by omega)]
          exact v_strictAnti _ (by rw [Fin.lt_def]; simp only; omega)
        · omega
        · rw [Int.cast_neg, hWv _ (by omega), hWb _ (by omega)]
          exact negb_lt_v _ _ _
        · rw [Int.cast_neg, Int.cast_neg, hWb _ (by omega), hWb _ (by omega), neg_lt_neg_iff]
          exact b_strictMono _ (by rw [Fin.lt_def]; simp only; omega)
      · rw [← Int.cast_lt (R := ℚ)]
        have h1 := hg.1
        have : (W.t : ℚ) = D.R.t := rfl
        linarith
      · rw [← Int.cast_lt (R := ℚ)]
        have h1 := hg.2 hlt
        have : (W.t : ℚ) = D.R.t := rfl
        linarith
    obtain ⟨-, -, -, hint, hdom, -⟩ := GlobalTheory.LowestKType.thetaSide W hH hg
    have hr : (D.sp.V j).rank = W.nV := D.sp.V_rank j hj1 hjm
    have hint' : ∀ i : Fin (D.sp.V j).rank, ∃ z : ℤ, W.lamPrime (i + 1) = z := fun i =>
      hint _ (by omega) (by have := i.2; omega)
    choose z hz using hint'
    have hanti : ∀ d i : ℕ, i + d + 1 ≤ W.nV → W.lamPrime (i + d + 1) ≤ W.lamPrime (i + 1) := by
      intro d i
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact (hdom (i + d + 1) (by omega) (by omega)).trans (ih (by omega))
    refine ⟨⟨z, ?_⟩, ⟨hj1, hj⟩, W, rfl, rfl, rfl, rfl, hWe, fun a => hWv (a + 2) a.2,
      fun a => hWb (a + 1) a.2, fun i => (hz i).symm⟩
    intro i i' hii
    rw [← Int.cast_le (R := ℚ), ← hz, ← hz]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ i' from hii)
    have := i'.2
    rw [hd]
    exact hanti d i (by omega)
  unfold Bridge.lamLdef
  rw [dif_pos h]
  exact h.choose_spec
end GlobalTheory.ForcedWeights
