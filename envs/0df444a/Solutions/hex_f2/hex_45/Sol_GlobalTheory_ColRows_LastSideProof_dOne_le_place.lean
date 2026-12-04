-- Prove2me | solution 1 for GlobalTheory.ColRows.LastSideProof.dOne_le_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:37.474166+00:00
-- url     : https://prove2.me/submissions/e87bdc16-feaf-4345-ba66-54903efe492b

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsInterlaceSameShift
import Definitions.hex_6d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastSideLogBound
import Theorems.hex_85.hex_37.Thm_GlobalTheory_ColRows_LastSideProof_ext_of
import Theorems.hex_3f.hex_b1.Thm_GlobalTheory_ColRows_LastSideProof_first_difference_eq_range_sum
import Theorems.hex_c1.hex_d1.Thm_GlobalTheory_ColRows_LastSideProof_dOne_le
import Theorems.hex_af.hex_7c.Thm_GlobalTheory_ColRows_LastSideProof_ext_lam_lo
import Theorems.hex_ad.hex_ec.Thm_GlobalTheory_ColRows_LastSideProof_ext_lam_hi
import Theorems.hex_ba.hex_5a.Thm_GlobalTheory_ColRows_LastSideProof_ext_sg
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
    ((GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum.dOne (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) : ℤ) : ℚ) ≤
      3 * ((Br.d0 (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) : ℤ) : ℚ) +
        ((W.hc u τ).u ⟨1, by have := R.m_add_three_le_k; omega⟩ - (W.hc u τ).v ⟨R.k - 2, by have := R.m_add_three_le_k; omega⟩ +
          5 / 2 - (R.k : ℚ)) +
        ((RowPar.of (W.hc u τ)).eAt (R.m - 1) - (RowPar.of (W.hc u τ)).eAt 0 - ((R.m : ℚ) - 1) * ((R.t : ℚ) + 1)) := by
  have hk := R.m_add_three_le_k
  have hm := R.two_le_m
  have hI := GlobalTheory.BranchMembers.interlace W hW u τ
  have hNn : R.N R.m - 1 = R.k + (R.m - 1) * (R.t + 1) + R.t := by
    have e : (R.m - 1) * (R.t + 1) + (R.t + 1) = R.m * (R.t + 1) := by
      rw [← Nat.succ_mul]; congr 1; omega
    unfold Ranks.N
    generalize (R.m - 1) * (R.t + 1) = A at e ⊢
    generalize R.m * (R.t + 1) = A' at e ⊢
    omega
  have hpn : R.k - 1 < R.N R.m - 1 := by rw [hNn]; omega
  have h1 := dOne_le (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) (R.k - 1) (by omega) hpn

  have hnonneg : ∀ i ∈ Finset.range (R.N R.m - 1), 0 ≤ ext (W.sgTrue τ) i - ext (W.lamTrue u R.m τ) (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h2 := (hI ⟨i, hi⟩).1
    rw [Br.aBr, ← ext_of (W.sgTrue τ), ← ext_of (W.lamTrue u R.m τ)] at h2
    exact h2
  have hsingle := Finset.single_le_sum hnonneg (Finset.mem_range.2 (by omega : R.k - 2 < R.N R.m - 1))
  rw [← first_difference_eq_range_sum (N_m_succ R)] at hsingle
  have e2 : R.k - 2 + 1 = R.k - 1 := by omega
  rw [e2] at hsingle
  have e3 : R.k - 1 + 1 = R.k + 0 * (R.t + 1) + 0 := by omega
  have hext : ext (W.lamTrue u R.m τ) (R.N R.m - 1) = ext (W.lamTrue u R.m τ) (R.k + (R.m - 1) * (R.t + 1) + R.t) :=
    congrArg _ hNn
  rw [e3, hext] at h1
  have l1 := ext_lam_lo W u τ 1 (by omega)
  have lk := ext_lam_lo W u τ (R.k - 1) (by omega)
  have lh0 := ext_lam_hi W u τ 0 0 (by omega) (by omega)
  have lh1 := ext_lam_hi W u τ (R.m - 1) R.t (by omega) (by omega)
  have s2 := ext_sg W u τ hW (R.k - 2) (by omega)
  rw [RowPar.sgHC_lo _ (by omega), RowPar.vb_lo _ (by omega)] at s2
  have h1q : ((GlobalTheory.IndefiniteRowSideFullHecke.OrthogonalNormSquareSum.dOne (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) : ℤ) : ℚ) ≤
      2 * ((Br.d0 (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) : ℤ) : ℚ) +
        ((ext (W.lamTrue u R.m τ) 1 : ℚ) - (ext (W.lamTrue u R.m τ) (R.k - 1) : ℚ)) +
        ((ext (W.lamTrue u R.m τ) (R.k + 0 * (R.t + 1) + 0) : ℚ) -
          (ext (W.lamTrue u R.m τ) (R.k + (R.m - 1) * (R.t + 1) + R.t) : ℚ)) := by exact_mod_cast h1
  have hsq : (ext (W.sgTrue τ) (R.k - 2) : ℚ) - (ext (W.lamTrue u R.m τ) (R.k - 1) : ℚ) ≤
      ((Br.d0 (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ) : ℤ) : ℚ) := by exact_mod_cast hsingle
  have ck1 : ((R.k - 1 : ℕ) : ℚ) = (R.k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have ck2 : ((R.k - 2 : ℕ) : ℚ) = (R.k : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have cm1 : ((R.m - 1 : ℕ) : ℚ) = (R.m : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [l1, lk, lh0, lh1] at h1q
  rw [s2, lk] at hsq
  simp only [ck1, ck2, cm1, Nat.cast_zero, Nat.cast_one] at h1q hsq
  unfold RowPar.sh at hsq
  have e4 : (⟨R.k - 2, by omega⟩ : Fin (R.k - 1)) = ⟨R.k - 2, by omega⟩ := rfl
  nlinarith [h1q, hsq]
end GlobalTheory.ColRows.LastSideProof
