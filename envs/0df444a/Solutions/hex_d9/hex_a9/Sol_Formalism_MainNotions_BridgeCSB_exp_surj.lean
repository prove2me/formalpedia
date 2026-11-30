-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.exp_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:12:18.401445+00:00
-- url     : https://prove2.me/submissions/15bfc484-332b-4aec-9d6c-41ea341cf550

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_11.hex_12.Thm_Formalism_MainNotions_BridgeCSB_Fil_exp_sub_exp
import Theorems.hex_af.hex_55.Thm_Formalism_MainNotions_BridgeCSB_adjH_sub
import Theorems.hex_20.hex_ca.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub_Pg
import Theorems.hex_86.hex_19.Thm_Formalism_MainNotions_BridgeCSB_Pg_of_Fil
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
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
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution {g : Mat k r} (hg : g ∈ Nset k r) : ∃ X ∈ lieN k r, NormedSpace.exp X = g := by
  obtain ⟨hgU, hg1⟩ := (mem_N_iff g).1 hg
  have key : ∀ p, 1 ≤ p → ∃ X ∈ lieN k r, Fil p (g - NormedSpace.exp X) := by
    intro p hp
    induction p with
    | zero => omega
    | succ p ih =>
      rcases Nat.eq_zero_or_pos p with h0 | hpos
      · subst h0
        exact ⟨0, zero_mem_lieN, by rw [NormedSpace.exp_zero]; exact hg1⟩
      obtain ⟨X, hX, hM⟩ := ih hpos
      obtain ⟨h, hhd⟩ : ∃ h, h = NormedSpace.exp X := ⟨_, rfl⟩
      obtain ⟨M, hMd⟩ : ∃ M, M = g - h := ⟨_, rfl⟩
      rw [← hhd, ← hMd] at hM
      have hhN : h ∈ Nset k r := hhd ▸ exp_mem_N hX
      obtain ⟨hhU, hh1⟩ := (mem_N_iff h).1 hhN
      obtain ⟨Z, hZd⟩ : ∃ Z, Z = Pg p M := ⟨_, rfl⟩
      have hgM : g = h + M := by rw [hMd]; abel

      have hsum : Fil (p + 1) (adjH M + M) := by
        have e1 := (mem_UH_iff g).1 hgU
        have e2 := (mem_UH_iff h).1 hhU
        rw [hgM, adjH_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e2] at e1
        have e3 : adjH M + M = -((adjH h - 1) * M + adjH M * (h - 1) + adjH M * M) := by
          have h0 : adjH h * M + (adjH M * h + adjH M * M) = 0 := by
            rw [show adjH h * M + (adjH M * h + adjH M * M) = (1 + adjH h * M + (adjH M * h + adjH M * M)) - 1 by abel,
              e1, sub_self]
          have h5 : (adjH h - 1) * M + adjH M * (h - 1) + adjH M * M =
              (adjH h * M + (adjH M * h + adjH M * M)) - M - adjH M := by
            simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
          rw [h5, h0]; abel
        rw [e3]
        refine Fil.neg (Fil.add (Fil.add ?_ ?_) ?_)
        · have := (show Fil 1 (adjH h - 1) by rw [← adjH_one, ← adjH_sub]; exact hh1.adjH).mul hM
          exact this.mono (by omega)
        · exact (hM.adjH.mul hh1).mono (by omega)
        · exact (hM.adjH.mul hM).mono (by omega)
      have hZ : Z ∈ lieN k r := by
        refine ⟨hZd ▸ (Fil.Pg p M).mono hpos, ?_⟩
        have := Pg_of_Fil hsum
        rwa [Pg_add, Pg_adjH, ← hZd] at this
      refine ⟨X + Z, lieN_add hX hZ, ?_⟩
      have e4 : g - NormedSpace.exp (X + Z) = (M - Z) -
          ((NormedSpace.exp (X + Z) - NormedSpace.exp X) - ((X + Z) - X)) := by
        rw [hMd, ← hhd]; abel
      rw [e4]
      refine Fil.sub (hZd ▸ hM.sub_Pg) (Fil.exp_sub_exp (hX.1.add hZ.1) hX.1 ?_)
      rw [add_sub_cancel_left, hZd]
      exact Fil.Pg p M
  obtain ⟨X, hX, h⟩ := key (2 * r + 1) (by omega)
  exact ⟨X, hX, (sub_eq_zero.1 (h.eq_zero le_rfl)).symm⟩
end Formalism.MainNotions.BridgeCSB
