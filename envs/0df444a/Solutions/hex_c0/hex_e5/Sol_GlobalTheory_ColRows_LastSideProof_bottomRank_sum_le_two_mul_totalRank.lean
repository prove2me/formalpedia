-- Prove2me | solution 1 for GlobalTheory.ColRows.LastSideProof.bottomRank_sum_le_two_mul_totalRank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:44:36.965991+00:00
-- url     : https://prove2.me/submissions/248577ae-e06f-46b9-b225-4da552251edc

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
import Theorems.hex_3f.hex_b1.Thm_GlobalTheory_ColRows_LastSideProof_first_difference_eq_range_sum
import Theorems.hex_56.hex_a3.Thm_GlobalTheory_ColRows_LastSideProof_first_difference_head_le
import Theorems.hex_74.hex_ac.Thm_GlobalTheory_ColRows_LastSideProof_sum_range_mul
import Theorems.hex_af.hex_7c.Thm_GlobalTheory_ColRows_LastSideProof_ext_lam_lo
import Theorems.hex_ba.hex_5a.Thm_GlobalTheory_ColRows_LastSideProof_ext_sg
import Theorems.hex_1d.hex_bc.Thm_GlobalTheory_ColRows_LastSideProof_block_sum
import Theorems.hex_18.hex_e7.Thm_Formalism_DivisionValues_interlace
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_46.hex_3a.Thm_Formalism_L2_Col_RowPar_sgHC_lo
import Theorems.hex_c2.hex_e5.Thm_Formalism_L2_Col_RowPar_vb_lo
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a0.hex_27.Thm_GlobalTheory_BranchFormula_expOf_apply
import Theorems.hex_81.hex_99.Thm_GlobalTheory_BranchFormula_splitLast_X_lastCol
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_BranchFormula_splitLast_X_lastRow
import Theorems.hex_23.hex_37.Thm_GlobalTheory_BranchFormula_splitLast_X_up
import Theorems.hex_65.hex_31.Thm_GlobalTheory_BranchMembers_interlace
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
attribute [local simp] GlobalTheory.BranchFormula.expOf_apply
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastCol
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_lastRow
attribute [local simp] GlobalTheory.BranchFormula.splitLast_X_up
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
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.ColRows GlobalTheory.ColRows.LastSideProof
variable {X : Fields} {Word : Type} {R : Ranks} (W : Wts X Word R) (hW : W.Ok) (u : Word) (τ : X.Tau)
include hW
namespace GlobalTheory.ColRows.LastSideProof
theorem _root_.solution :
    ((Br.d0 (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) : ℤ) : ℚ) ≤
      (W.hc u τ).v ⟨0, by have := R.m_add_three_le_k; omega⟩ - (W.hc u τ).u ⟨R.k - 1, by have := R.m_add_three_le_k; omega⟩ -
        (R.k : ℚ) + 3 / 2 +
        ∑ B ∈ Finset.range R.m, ((RowPar.of (W.hc u τ)).eAt B - (RowPar.of (W.hc u τ)).bAt B - ((R.t : ℚ) + 1) / 2) := by
  have hk := R.m_add_three_le_k
  have hI := GlobalTheory.BranchMembers.interlace W hW u τ
  have hn : R.N R.m - 1 = (R.k - 1) + R.m * (R.t + 1) := by unfold Ranks.N; omega
  have hhead := first_difference_head_le (N_m_succ R) _ _ hI (R.k - 1) (by omega) (by omega)
  have hsplit : ∀ f : ℕ → ℤ, ∑ i ∈ Finset.range (R.N R.m - 1), f i =
      ∑ i ∈ Finset.range (R.k - 1), f i + ∑ x ∈ Finset.range (R.m * (R.t + 1)), f (R.k - 1 + x) := fun f => by
    rw [hn, Finset.sum_range_add]
  rw [first_difference_eq_range_sum, hsplit]
  push_cast
  have hhead' : (∑ i ∈ Finset.range (R.k - 1), ((ext (W.sgTrue τ) i : ℚ) - (ext (W.lamTrue u R.m τ) (i + 1) : ℚ))) ≤
      (ext (W.sgTrue τ) 0 : ℚ) - (ext (W.lamTrue u R.m τ) (R.k - 1) : ℚ) := by exact_mod_cast hhead
  have htail : ∑ x ∈ Finset.range (R.m * (R.t + 1)),
      ((ext (W.sgTrue τ) (R.k - 1 + x) : ℚ) - (ext (W.lamTrue u R.m τ) (R.k - 1 + x + 1) : ℚ)) =
      ∑ B ∈ Finset.range R.m, ((RowPar.of (W.hc u τ)).eAt B - (RowPar.of (W.hc u τ)).bAt B - ((R.t : ℚ) + 1) / 2) := by
    rw [sum_range_mul (fun x => (ext (W.sgTrue τ) (R.k - 1 + x) : ℚ) - (ext (W.lamTrue u R.m τ) (R.k - 1 + x + 1) : ℚ))]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [← block_sum W hW u τ B (Finset.mem_range.1 hB)]
    push_cast
    rfl
  rw [htail]
  have s0 := ext_sg W u τ hW 0 (by unfold Ranks.N; omega)
  rw [RowPar.sgHC_lo _ (by omega), RowPar.vb_lo _ (by omega)] at s0
  have l1 := ext_lam_lo W u τ (R.k - 1) (by omega)
  have ck : ((R.k - 1 : ℕ) : ℚ) = (R.k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [s0, l1, ck] at hhead'
  unfold RowPar.sh at hhead'
  push_cast at hhead'
  linarith
end GlobalTheory.ColRows.LastSideProof
