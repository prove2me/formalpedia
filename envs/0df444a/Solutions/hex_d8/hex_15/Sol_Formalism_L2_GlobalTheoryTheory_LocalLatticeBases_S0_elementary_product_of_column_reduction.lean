-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.elementary_product_of_column_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:29:34.406197+00:00
-- url     : https://prove2.me/submissions/510f5896-ebb5-4351-bd8f-db08b029cae3

import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_3c.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SecondBranchInclLengthOfLengths
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Theorems.hex_36.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diagonal_update_mem_elementary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_36.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_adj
import Theorems.hex_17.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_det_mem
import Theorems.hex_cd.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_elim
import Theorems.hex_a4.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_gen_mem
import Theorems.hex_7d.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_mul_single_apply
import Theorems.hex_00.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_sum_det
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_sum_mem
import Theorems.hex_7c.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diagonal_update_mem_elementary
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions NumberField
variable {O : Subring ℂ} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (hL : bwD_Loc O) (N M : Matrix (Fin r) (Fin r) ℂ)
    (hM : bwD_Int O M) (hNM : N * M = 1)
    (j : Fin r) (av : Fin r → ℂ) (hav : ∀ k, av k ∈ O)
    (hcol : ∀ k, k ≠ j → ∀ a, N a k - N a j * av k ∈ O) : M ∈ bwA_EO O r := by
  classical
  set p := M.det with hpdef
  have hdet : N.det * p = 1 := by rw [hpdef, ← Matrix.det_mul, hNM, Matrix.det_one]
  have hMN : M * N = 1 := mul_eq_one_comm.1 hNM
  have hadj : M.adjugate = p • N := by
    calc M.adjugate = M.adjugate * (M * N) := by rw [hMN, Matrix.mul_one]
      _ = p • N := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hpN : ∀ a b, N a b * p ∈ O := fun a b => by
    have := bwD_Int_adj hM a b
    rw [hadj, Matrix.smul_apply, smul_eq_mul, mul_comm] at this; exact this
  set X : Matrix (Fin r) (Fin r) ℂ := ∑ k ∈ Finset.univ.erase j, Matrix.single j k (av k) with hX
  have hXX0 : ∀ k ∈ Finset.univ.erase j, ∀ k' ∈ Finset.univ.erase j,
      Matrix.single j k (av k) * Matrix.single j k' (av k') = 0 := fun k hk k' _ =>
    Matrix.single_mul_single_of_ne _ _ _ _ (Finset.ne_of_mem_erase hk) _
  have hXX0' : ∀ k ∈ Finset.univ.erase j, ∀ k' ∈ Finset.univ.erase j,
      Matrix.single j k (-av k) * Matrix.single j k' (-av k') = 0 := fun k hk k' _ =>
    Matrix.single_mul_single_of_ne _ _ _ _ (Finset.ne_of_mem_erase hk) _
  have hXX : X * X = 0 := by
    rw [hX, Finset.sum_mul_sum]
    exact Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun i' hi' => hXX0 i hi i' hi'))
  have hQE : 1 - X ∈ bwA_EO O r := by
    have e : 1 - X = 1 + ∑ k ∈ Finset.univ.erase j, Matrix.single j k (-av k) := by
      rw [hX, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [Matrix.single_neg]
    rw [e]
    exact bwD_sum_mem _ _ (fun k _ => bwD_gen_mem _ _ (O.neg_mem (hav k))) hXX0'
  have hQdet : (1 + X).det = 1 := bwD_sum_det _ _
    (fun k hk => Matrix.det_transvection_of_ne j k (Finset.ne_of_mem_erase hk).symm (av k)) hXX0
  have hNX : ∀ a b, (N * X) a b = if b ∈ Finset.univ.erase j then N a j * av b else 0 := by
    intro a b
    rw [hX, Finset.mul_sum, Matrix.sum_apply]
    simp_rw [bwD_mul_single_apply]
    rw [Finset.sum_ite_eq]
  have h1X : (1 - X) * (1 + X) = 1 := by rw [sub_mul, one_mul, mul_add, mul_one, hXX]; abel
  set N' := N * (1 - X) with hN'def
  have hN' : ∀ a b, N' a b = N a b - if b ∈ Finset.univ.erase j then N a j * av b else 0 := by
    intro a b; rw [hN'def, mul_sub, mul_one, Matrix.sub_apply, hNX]
  have hN'Q : N' * (1 + X) = N := by rw [hN'def, Matrix.mul_assoc, h1X, Matrix.mul_one]
  have hN'det : N'.det = N.det := by
    have := congrArg Matrix.det hN'Q; rw [Matrix.det_mul, hQdet, mul_one] at this; exact this
  set N'' := N' * Matrix.diagonal (Function.update 1 j p) with hN''def
  have hN''I : bwD_Int O N'' := by
    intro a b
    rw [hN''def, Matrix.mul_diagonal, hN']
    by_cases hb : b = j
    · subst hb
      rw [if_neg (fun h => (Finset.mem_erase.1 h).1 rfl), sub_zero, Function.update_self]
      exact hpN a b
    · rw [if_pos (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩), Function.update_of_ne hb, Pi.one_apply, mul_one]
      exact hcol b hb a
  have hN''det : N''.det = 1 := by
    rw [hN''def, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ j), hN'det]
    simpa using hdet
  have hinvE : N''.adjugate ∈ bwA_EO O r :=
    bwD_elim hL _ (bwD_Int_adj hN''I) ⟨N'', hN''I, by rw [Matrix.mul_adjugate, hN''det, one_smul]⟩
  have hY : N * ((1 - X) * Matrix.diagonal (Function.update 1 j p) * N''.adjugate) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hN'def, ← hN''def, Matrix.mul_adjugate, hN''det, one_smul]
  have hYN := mul_eq_one_comm.1 hY
  have hM' : M = (1 - X) * Matrix.diagonal (Function.update 1 j p) * N''.adjugate := by
    calc M = ((1 - X) * Matrix.diagonal (Function.update 1 j p) * N''.adjugate) * N * M := by
          rw [hYN, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc _ N M, hNM, Matrix.mul_one]
  rw [hM']
  exact (bwA_EO O r).mul_mem ((bwA_EO O r).mul_mem hQE (diagonal_update_mem_elementary j (bwD_det_mem hM))) hinvE
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
