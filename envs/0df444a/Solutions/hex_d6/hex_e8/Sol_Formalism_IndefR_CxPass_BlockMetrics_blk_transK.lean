-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.blk_transK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:49:56.153638+00:00
-- url     : https://prove2.me/submissions/e436a5ef-eff7-4ea3-ad94-0f91f81d4448

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_77.hex_99.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_adj
import Theorems.hex_12.hex_15.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_ext
import Theorems.hex_95.hex_f3.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_transAbs
import Theorems.hex_c4.hex_fe.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_smulH
import Theorems.hex_93.hex_85.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_cut
import Theorems.hex_7b.hex_23.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_vE_inj
import Theorems.hex_69.hex_69.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_fix
import Theorems.hex_d0.hex_58.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_HV
import Theorems.hex_3b.hex_d2.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_HV_bot
import Theorems.hex_6d.hex_cf.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_gg
import Theorems.hex_2a.hex_3b.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_range
import Theorems.hex_8c.hex_57.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_adjE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4f.hex_1a.Thm_Formalism_L2_DIV_BlockDat_Pq_orth
import Theorems.hex_54.hex_bb.Thm_Formalism_L2_DIV_BlockDat_toF_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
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
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution (B : BlockDat K G Pl0) {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ) (Z : Submodule K B.S.Forms)
    (hZ : ∀ g, Z ≤ Z.comap (B.r g))
    (J : Matrix (Fin (B.dZ ⟨X, ⊥, 1⟩ Z)) (Fin (B.dZ ⟨X, P, ψ⟩ Z)) K)
    (hJ : ∀ x, B.toF ⟨X, ⊥, 1⟩ Z (J *ᵥ x) = B.toF ⟨X, P, ψ⟩ Z x) :
    (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩) * (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) = 1 ∧
    B.vE ⟨X, ⊥, 1⟩ * (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) = B.vE ⟨X, P, ψ⟩ ∧
    B.vE ⟨X, ⊥, 1⟩ * ((B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩)) =
      B.S.gaMat B.r (goodAt X P ψ) * B.vE ⟨X, ⊥, 1⟩ ∧
    (∃ NK, B.Pq ⟨X, ⊥, 1⟩ Z * ((B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩)) =
      NK * B.Pq ⟨X, ⊥, 1⟩ Z) ∧
    B.Pq ⟨X, ⊥, 1⟩ Z * (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) = J * B.Pq ⟨X, P, ψ⟩ Z ∧
    Function.Injective J.mulVec := by
  have hcb := blk_cut B hv0 h X hX P ψ
  have hcg := blk_cut B hv0 h X hX ⊥ 1
  have hfb := blk_fix B hv0 h X hX P ψ
  have hgg := blk_gg B X hX P ψ
  have hvC : B.vE ⟨X, ⊥, 1⟩ * (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) = B.vE ⟨X, P, ψ⟩ := by
    calc B.vE ⟨X, ⊥, 1⟩ * (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩)
        = B.S.gaMat B.r (goodAt X ⊥ 1) * B.vE ⟨X, P, ψ⟩ := by rw [← Matrix.mul_assoc, hcg.2]
      _ = B.S.gaMat B.r (goodAt X ⊥ 1) * (B.S.gaMat B.r (goodAt X P ψ) * B.vE ⟨X, P, ψ⟩) := by rw [hfb]
      _ = B.vE ⟨X, P, ψ⟩ := by rw [← Matrix.mul_assoc, hgg, hfb]
  have hDC : (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩) * (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) = 1 := by
    rw [Matrix.mul_assoc, hvC, hcb.1.1]
  have hvD : B.vE ⟨X, P, ψ⟩ * (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩) =
      B.S.gaMat B.r (goodAt X P ψ) * B.vE ⟨X, ⊥, 1⟩ := by
    rw [← Matrix.mul_assoc, hcb.2]
  have hvE : B.vE ⟨X, ⊥, 1⟩ * ((B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩)) =
      B.S.gaMat B.r (goodAt X P ψ) * B.vE ⟨X, ⊥, 1⟩ := by
    rw [← Matrix.mul_assoc, hvC, hvD]
  have hHg := blk_HV_bot B X
  have hadj := blk_adjE B hv0 h X hX P ψ
  have hEadj : ((B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩))ᴴ * B.HV ⟨X, ⊥, 1⟩ =
      B.HV ⟨X, ⊥, 1⟩ * ((B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩)) := by
    rw [hHg]; exact blk_adj _ _ _ _ _ _ hvE hvE hadj
  have hP0 : (Nat.card P : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hHb := blk_smulH B.S.H _ _ _ _ _ _ hP0 hHg (blk_HV B X P ψ) hvC
  have hzJ : B.zE ⟨X, ⊥, 1⟩ Z * J = (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * B.zE ⟨X, P, ψ⟩ Z := by
    apply blk_ext; intro x
    apply blk_vE_inj B ⟨X, ⊥, 1⟩
    have h1 := hJ x
    rw [BlockDat.toF_apply, BlockDat.toF_apply] at h1
    have h2 := B.S.basis.equivFun.symm.injective h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc (B.vE ⟨X, ⊥, 1⟩) (B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩), hvC]
    simpa only [Matrix.mulVec_mulVec] using h2
  have hJi : Function.Injective J.mulVec := by
    intro x y hxy
    have h1 : ((B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * B.zE ⟨X, P, ψ⟩ Z) *ᵥ x =
        ((B.vPr ⟨X, ⊥, 1⟩ * B.vE ⟨X, P, ψ⟩) * B.zE ⟨X, P, ψ⟩ Z) *ᵥ y := by
      rw [← hzJ, ← Matrix.mulVec_mulVec, hxy, Matrix.mulVec_mulVec]
    have h2 := congrArg (fun w => (B.vPr ⟨X, P, ψ⟩ * B.vE ⟨X, ⊥, 1⟩) *ᵥ w) h1
    simp only [Matrix.mulVec_mulVec] at h2
    rw [← Matrix.mul_assoc, hDC, Matrix.one_mul] at h2
    exact (subspace_image_spec K _ (B.Z0 ⟨X, P, ψ⟩ Z)).1 h2
  obtain ⟨W, hW⟩ := blk_range B ⟨X, ⊥, 1⟩ ⟨X, ⊥, 1⟩ Z hZ _ (goodAt X P ψ) hvE
  obtain ⟨V, hV⟩ := blk_range B ⟨X, ⊥, 1⟩ ⟨X, P, ψ⟩ Z hZ _ (goodAt X P ψ) hvD
  have hPg := BlockDat.Pq_orth (B := B) (ℓ := ⟨X, ⊥, 1⟩) (Z := Z) hv0 h hX
  have hPb := BlockDat.Pq_orth (B := B) (ℓ := ⟨X, P, ψ⟩) (Z := Z) hv0 h hX
  obtain ⟨e1, e2⟩ := blk_transAbs _ _ _ _ _ _ rfl hPg hPb _ _ hDC hEadj _ hHb W hW V hV J hzJ
  exact ⟨hDC, hvC, hvE, ⟨_, e1⟩, e2, hJi⟩
end Formalism.IndefR.CxPass.BlockMetrics
