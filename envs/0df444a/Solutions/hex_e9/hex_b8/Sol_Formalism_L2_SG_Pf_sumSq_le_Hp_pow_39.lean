-- Prove2me | solution 1 for Formalism.L2.SG.Pf.sumSq_le_Hp_pow_39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:12:00.096526+00:00
-- url     : https://prove2.me/submissions/9f1fb4d4-6128-4702-a4b2-8a612d37913c

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_f5.hex_bd.Thm_Formalism_L2_SG_Pf_massSubset_le_geometric
import Theorems.hex_cc.hex_40.Thm_Formalism_L2_SG_Pf_sum_wt_mul_massS_le_inv_pow_mul_total_mass
import Theorems.hex_5f.hex_15.Thm_Formalism_L2_SG_Pf_Icard_le_be
import Theorems.hex_da.hex_a1.Thm_Formalism_L2_SG_Pf_nnR_nonneg
import Theorems.hex_39.hex_7e.Thm_Formalism_L2_SG_Pf_be_log
import Theorems.hex_f5.hex_09.Thm_Formalism_L2_SG_Pf_rpow_thirty_nine_eq_pow
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d9.hex_4d.Thm_Formalism_HermitianLatticeCounting_Final_S4_global_assembly_doubled
import Theorems.hex_26.hex_f7.Thm_Formalism_MainNotions_BridgeLemma_amp_split
import Theorems.hex_ba.hex_cf.Thm_Formalism_MainNotions_BridgeLemma_massS_nonneg
import Theorems.hex_a6.hex_96.Thm_Formalism_MainNotions_BridgeLemma_nn_eq
import Theorems.hex_c6.hex_42.Thm_Formalism_MainNotions_BridgeLemma_norm_amp_le
import Theorems.hex_47.hex_96.Thm_Formalism_MainNotions_BridgeLemma_sumSq_eq
import Theorems.hex_ae.hex_b1.Thm_Formalism_MainNotions_BridgeLemma_wt_nonneg
import Theorems.hex_9f.hex_7a.Thm_Formalism_MainNotions_KappaEndpoints_ng_Hp_ge_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_15.hex_42.Thm_Formalism_REAL_sumSq
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hOK : M.OK) {k : ℕ} (hk : 4 * r + 7 ≤ k) (hG : P.Gv ≠ 0)
    (hex : ∃ (d : Datum P) (t : Term V M r), IsTermOver P d t)
    (hHp : StepHp P) {R : Reps P} {d0 : Datum P} (hS : Steps k R d0) (S : Term V M r → Prop) :
    sumSq R d0 S ≤ ENNReal.ofReal (P.Hp ^ ((39 : ℝ) * ((r : ℝ) + 1) ^ 2)) * nn R d0 := by
  obtain ⟨hFin, hBB, hC2, hC1, -, -, -⟩ := hS
  obtain ⟨d1, t1, ht1⟩ := hex
  have hH : 1 ≤ P.Hp := ng_Hp_ge_one hOK hG ht1
  have hq2 := two_le_residue_card hOK
  have hq : (2 : ℝ) ≤ qF F := by exact_mod_cast hq2
  have hH2 : (2 : ℝ) ≤ P.Hp := le_trans hq hHp
  have hN2 : 2 ≤ ⌊P.Hp⌋₊ := Nat.le_floor (by exact_mod_cast hH2)
  let typ : Term V M r → Fin ⌊P.Hp⌋₊ := fun t =>
    if h : Nat.log (qF F) (be H t) < ⌊P.Hp⌋₊ then ⟨_, h⟩ else ⟨0, by omega⟩
  have htyp : ∀ (d : Datum P) (t : Term V M r), IsTermOver P d t → be H t = qF F ^ (typ t : ℕ) := by
    intro d t ht
    obtain ⟨h1, h2⟩ := be_log hOK hBB ht
    simp only [typ, dif_pos h2]
    exact h1
  have hk2 : 2 ≤ k := by omega
  set Ds := hFin.1.choose with hDs
  have hcard : (Fintype.card (Fin ⌊P.Hp⌋₊) : ℝ) ≤ P.Hp := by
    simp only [Fintype.card_fin]
    exact Nat.floor_le (by linarith)
  have hc2 : ∀ (τ : Fin ⌊P.Hp⌋₊) (d : Ds), massS R d.1.1 (fun t => S t ∧ typ t = τ) ≤
      2 * P.Hp ^ (9 * (r + 1) ^ 2 + 12 * (r + 1)) * ((qF F : ℝ) ^ (τ : ℕ)) ^ (k - 1) := by
    intro τ d
    have h1 := massSubset_le_geometric hOK hk2 hBB hC2 hH d.1.1 (hFin.2 d.1) (fun t => S t ∧ typ t = τ) τ (fun t ht hSt => by
      have hT := (R.hRT d.1.1).1 ht
      have hb := htyp d.1.1 t hT
      obtain ⟨hF, _⟩ := hBB d.1.1 t hT
      calc Icard H t ≤ be H t := Icard_le_be hF
        _ = _ := by rw [hb, hSt.2])
    unfold A0 at h1
    exact h1
  have hc1 : ∀ τ : Fin ⌊P.Hp⌋₊,
      ∑ d : Ds, Datum.wt d0 d.1.1 * massS R d.1.1 (fun t => S t ∧ typ t = τ) ≤
        4 * P.Hp ^ (4 * (r + 1)) * (((qF F : ℝ) ^ (τ : ℕ)) ^ (k - 1))⁻¹ *
          ∑ d : Ds, Datum.wt d0 d.1.1 * ∑' t : R.RT d.1.1, mu P t.1 := by
    intro τ
    have := sum_wt_mul_massS_le_inv_pow_mul_total_mass hC1 hH Ds hFin.1.choose_spec hFin.2 (qF F ^ (τ : ℕ))
      (Nat.one_le_pow _ _ (by omega)) (fun t => S t ∧ typ t = τ)
      (fun d t ht hSt => by rw [htyp d t ((R.hRT d).1 ht), hSt.2])
    unfold A1 at this
    push_cast at this
    exact this
  have key := Formalism.HermitianLatticeCounting.Final.S4.global_assembly_doubled k r P.Hp
    (∑ d : Ds, Datum.wt d0 d.1.1 * ∑' t : R.RT d.1.1, mu P t.1) Ds (Fin ⌊P.Hp⌋₊)
    (fun d => Datum.wt d0 d.1.1) (fun τ d => amp R d.1.1 (fun t => S t ∧ typ t = τ))
    (fun τ d => massS R d.1.1 (fun t => S t ∧ typ t = τ)) (fun τ => (qF F : ℝ) ^ (τ : ℕ))
    hH2 (nnR_nonneg _ _) (fun d => wt_nonneg _ _) hcard (fun τ => one_le_pow₀ (by linarith))
    (fun τ d => massS_nonneg _ _ _) hc2 hc1 (fun τ d => norm_amp_le (ng_norm_om hOK) R _ (hFin.2 d.1) _)
  rw [sumSq_eq R d0 Ds hFin.1.choose_spec, nn_eq R d0 Ds hFin.1.choose_spec hFin.2,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [rpow_thirty_nine_eq_pow]
  refine le_trans (le_of_eq ?_) key
  exact Finset.sum_congr rfl (fun d _ => by rw [amp_split (ng_norm_om hOK) R d.1.1 (hFin.2 d.1) _ typ])
end Formalism.L2.SG.Pf
