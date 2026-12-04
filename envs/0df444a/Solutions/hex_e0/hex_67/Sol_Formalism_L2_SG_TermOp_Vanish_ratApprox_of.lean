-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.ratApprox_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:26:56.985768+00:00
-- url     : https://prove2.me/submissions/00d6adb7-dac3-4fde-849d-0383cd3983e3

import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_58.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfKer
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_f7.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipLatPf
import Definitions.hex_0f.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfApprox
import Theorems.hex_c9.hex_57.Thm_Formalism_L2_SG_TermOp_Vanish_star_integral
import Theorems.hex_37.hex_79.Thm_Formalism_L2_SG_TermOp_Vanish_gr_mul
import Theorems.hex_54.hex_c4.Thm_Formalism_L2_SG_TermOp_Vanish_gr_unitary
import Theorems.hex_22.hex_88.Thm_Formalism_L2_SG_TermOp_Vanish_norm_proj_entry_le
import Theorems.hex_ef.hex_b1.Thm_P2M_Formalism_L2_SG_TermOp_Vanish_proj_sub__6354caa8f509
import Theorems.hex_1e.hex_b8.Thm_Formalism_L2_SG_TermOp_Vanish_map_proj
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_84.hex_6d.Thm_Formalism_L2_SG_Pf_UnipB_JB_graded
import Theorems.hex_c7.hex_4f.Thm_Formalism_L2_SG_Pf_UnipB_JB_herm
import Theorems.hex_58.hex_3d.Thm_Formalism_L2_SG_Pf_UnipB_lvk_f
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_Pf_UnipB_lvk_inl
import Theorems.hex_33.hex_aa.Thm_Formalism_L2_SG_Pf_UnipB_lvk_w
import Theorems.hex_aa.hex_14.Thm_Formalism_L2_SG_Pf_Unip_conj_proj
import Theorems.hex_ee.hex_c9.Thm_Formalism_L2_SG_Pf_Unip_inPat_proj
import Theorems.hex_2a.hex_dc.Thm_Formalism_L2_SG_Pf_Unip_proj_of_skew
import Theorems.hex_9b.hex_80.Thm_Formalism_L2_SG_Pf_Unip_proj_skew
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_80.hex_69.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__graded_01a295f75eb4
import Theorems.hex_8f.hex_e8.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__herm_a30f39edc0e6
import Theorems.hex_12.hex_36.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__mul_JB_83d62f7dad5f
import Theorems.hex_5f.hex_f5.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB_mul_JB__48d1fe0d1ff3
import Theorems.hex_f6.hex_6b.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__mul_2d583111494c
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_f
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_inl
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_w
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (hS : RatSolApprox) (hD : JBDenom) : RatApprox := by
  intro D X M hM k hk d hd
  let _ : Invertible (2 : X.B.I.E) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  obtain ⟨c, hc, B, B', hB, hB'⟩ := hD D X
  have hN : 1 ≤ 2 * d * (c * c) := by
    have := Nat.mul_pos (Nat.mul_pos two_pos hd) (Nat.mul_pos hc hc); omega
  obtain ⟨C1, hC1⟩ := hS D X (Gr X (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E))
    (Gr X ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)) k (2 * d * (c * c)) hN
  have hJ0 : 0 ≤ ∑ v, ∑ i, ∑ j, ‖JBv X v i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hJ'0 : 0 ≤ ∑ v, ∑ i, ∑ j, ‖JBv' X v i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hJb : ∀ v i j, ‖JBv X v i j‖ ≤ ∑ v, ∑ i, ∑ j, ‖JBv X v i j‖ := fun v i j => by
    calc ‖JBv X v i j‖ ≤ ∑ j', ‖JBv X v i j'‖ :=
          Finset.single_le_sum (f := fun j' => ‖JBv X v i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', ‖JBv X v i' j'‖ :=
          Finset.single_le_sum (f := fun i' => ∑ j', ‖JBv X v i' j'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Finset.mem_univ i)
      _ ≤ ∑ v, ∑ i, ∑ j, ‖JBv X v i j‖ := Finset.single_le_sum (f := fun v' => ∑ i', ∑ j', ‖JBv X v' i' j'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Finset.mem_univ v)
  have hJ'b : ∀ v i j, ‖JBv' X v i j‖ ≤ ∑ v, ∑ i, ∑ j, ‖JBv' X v i j‖ := fun v i j => by
    calc ‖JBv' X v i j‖ ≤ ∑ j', ‖JBv' X v i j'‖ :=
          Finset.single_le_sum (f := fun j' => ‖JBv' X v i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', ‖JBv' X v i' j'‖ :=
          Finset.single_le_sum (f := fun i' => ∑ j', ‖JBv' X v i' j'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Finset.mem_univ i)
      _ ≤ ∑ v, ∑ i, ∑ j, ‖JBv' X v i j‖ := Finset.single_le_sum (f := fun v' => ∑ i', ∑ j', ‖JBv' X v' i' j'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Finset.mem_univ v)
  generalize hbJ : (∑ v, ∑ i, ∑ j, ‖JBv X v i j‖) = bJ at hJ0 hJb
  generalize hbJ' : (∑ v, ∑ i, ∑ j, ‖JBv' X v i j‖) = bJ' at hJ'0 hJ'b
  generalize ha : max C1 0 = a
  have ha0 : 0 ≤ a := ha ▸ le_max_right _ _
  have haC : C1 ≤ a := ha ▸ le_max_left _ _
  refine ⟨a + Fintype.card (Kap X) * (Fintype.card (Kap X) * (bJ' * a) * bJ), fun P hP => ?_⟩
  obtain ⟨Y0, hk0, h10, ⟨A, hA⟩, hC⟩ := hC1 P (fun v => ⟨(hP v).1, (hP v).2.1⟩)
  refine ⟨proj (JB X) (JB' X) Y0, inPat_proj (JB_graded X) (JB'_graded X) hk0, ?_,
    proj_skew (JB_herm X) (JB'_herm X) (JB'_mul_JB X) (JB_mul_JB' X) Y0, ?_, ?_⟩
  · rw [conj_proj (JB_herm X) (JB'_herm X) (JB'_mul_JB X) (JB_mul_JB' X) (gr_unitary X M hM) (gr_mul X M)]
    exact inPat_proj (JB_graded X) (JB'_graded X) h10
  · choose s hs using fun i j => star_integral X (A j i)
    set As : Matrix (Kap X) (Kap X) (𝓞 X.B.I.E) := Matrix.of fun i j => s i j with hAsd
    set Am := A.map (fun a => (a : X.B.I.E)) with hAm
    set Asm := As.map (fun a => (a : X.B.I.E)) with hAsm
    set Bm_ := B.map (fun a => (a : X.B.I.E)) with hBm
    set B'm := B'.map (fun a => (a : X.B.I.E)) with hB'm
    have hAs : Amᴴ = Asm := by
      ext i j; simp [Am, Asm, As, hs, conjTranspose_apply]
    have e1 : JB' X * Y0ᴴ * JB X = ((2 * d : ℕ) : X.B.I.E) • (B'm * Asm * Bm_) := by
      rw [hA, conjTranspose_smul, star_natCast, Matrix.mul_smul, Matrix.smul_mul, hAs, ← hB, ← hB',
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
      congr 1
      push_cast; ring
    refine ⟨(c * c) • A - B' * As * B, ?_⟩
    have e2 : ((c * c) • A - B' * As * B).map (fun a => (a : X.B.I.E)) =
        ((c * c : ℕ) : X.B.I.E) • Am - B'm * Asm * Bm_ := by
      have h := (algebraMap (𝓞 X.B.I.E) X.B.I.E).mapMatrix.map_sub ((c * c) • A) (B' * As * B)
      rw [map_nsmul, map_mul, map_mul] at h
      simp only [RingHom.mapMatrix_apply] at h
      rw [Nat.cast_smul_eq_nsmul]
      exact h
    rw [e2]
    unfold proj Formalism.L2.SG.Pf.Unip.sharp
    rw [e1, hA]
    have e3 : ((2 * d * (c * c) : ℕ) : X.B.I.E) • Am - ((2 * d : ℕ) : X.B.I.E) • (B'm * Asm * Bm_) =
        (2 : X.B.I.E) • ((d : X.B.I.E) • (((c * c : ℕ) : X.B.I.E) • Am - B'm * Asm * Bm_)) := by
      push_cast
      module
    rw [e3, smul_smul, invOf_mul_self, one_smul]
  · intro v i j
    have hskew := proj_of_skew (JBv'_mul X v) (hP v).2.2
    rw [map_proj X v, show (JB X).map (X.B.I.φ v) = JBv X v from rfl,
      show (JB' X).map (X.B.I.φ v) = JBv' X v from rfl, ← hskew, proj_sub']
    exact norm_proj_entry_le (JBv X v) (JBv' X v) _ a bJ bJ' ha0 hJ0 hJ'0
      (fun i j => (hC v i j).trans haC) (hJb v) (hJ'b v) i j
end Formalism.L2.SG.TermOp.Vanish
