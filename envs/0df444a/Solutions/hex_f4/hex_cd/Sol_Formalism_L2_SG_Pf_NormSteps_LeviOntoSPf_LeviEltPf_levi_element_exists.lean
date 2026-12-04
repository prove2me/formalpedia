-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.levi_element_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:59.355584+00:00
-- url     : https://prove2.me/submissions/f88f165f-4849-4ece-9c22-05dcc83ace9e

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt
import Theorems.hex_64.hex_89.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_rowM_mulVec
import Theorems.hex_c4.hex_3b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_colM_mulVec
import Theorems.hex_17.hex_28.Thm_P2M_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_cT_sub__dbe014102d4a
import Theorems.hex_72.hex_24.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_cT_cT
import Theorems.hex_e1.hex_60.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_Mk_cT
import Theorems.hex_7b.hex_5e.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_sig_eta_ew
import Theorems.hex_74.hex_07.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_Mk_inv
import Theorems.hex_64.hex_73.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_hA_sum_smul
import Theorems.hex_8a.hex_7b.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_add
import Theorems.hex_43.hex_13.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_sub
import Theorems.hex_fa.hex_7c.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_mul
import Theorems.hex_14.hex_be.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_sum
import Theorems.hex_4c.hex_c7.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_one
import Theorems.hex_d8.hex_16.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_zero
import Theorems.hex_97.hex_e7.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_zmod
import Theorems.hex_0d.hex_76.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_Mk_int
import Theorems.hex_70.hex_90.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_Mk_fix
import Theorems.hex_f4.hex_fe.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_one_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_d9.hex_34.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_smul_left
import Theorems.hex_22.hex_e5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
variable (u : D.what₂.Word)
variable {η : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} {b d : Fin D.R.k → VA X.B.I}
namespace Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
theorem _root_.solution : LeviElt TR u := by
  intro η b d h C C' hC h1 h2
  obtain ⟨-, -, hew, -, -, hbd, hfix, -, hcong⟩ := id h
  have hb : ∀ i, b i ∈ X.B.I.Lf := fun i => (hbd i).1
  have hd : ∀ i, d i ∈ X.B.I.Lf := fun i => (hbd i).2.1
  have hX : ∀ i j, (C - 1) i j ∈ IntAf X.B.I.F X.B.I.E := fun i j => by
    rw [Matrix.sub_apply]; exact sub_mem (hC i j).1 (one_int i j)
  have hX' : ∀ i j, (C' - 1) i j ∈ IntAf X.B.I.F X.B.I.E := fun i j => by
    rw [Matrix.sub_apply]; exact sub_mem (hC i j).2 (one_int i j)
  have hY : ∀ i j, (Formalism.UG.cT (sigA X.B.I) C' - 1) i j ∈ IntAf X.B.I.F X.B.I.E := fun i j => by
    rw [Matrix.sub_apply]
    exact sub_mem (sigA_mem X.B.I (hC j i).2) (one_int i j)
  have hY' : ∀ i j, (Formalism.UG.cT (sigA X.B.I) C - 1) i j ∈ IntAf X.B.I.F X.B.I.E := fun i j => by
    rw [Matrix.sub_apply]
    exact sub_mem (sigA_mem X.B.I (hC j i).1) (one_int i j)
  have hMN := Mk_inv h C C' h1
  have hNM := Mk_inv h C' C h2
  let g : GL (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) :=
    ⟨Mk X.B.I b d (C - 1) (Formalism.UG.cT (sigA X.B.I) C' - 1), Mk X.B.I b d (C' - 1) (Formalism.UG.cT (sigA X.B.I) C - 1),
      hMN, hNM⟩
  have hU : g ∈ Formalism.UG.UPts X.B.I.cm.sig X.B.I.J (Af X.B.I.F) := by
    show Formalism.UG.cT (sigA X.B.I) (Mk X.B.I b d (C - 1) (Formalism.UG.cT (sigA X.B.I) C' - 1)) * Jf X.B.I *
      Mk X.B.I b d (C - 1) (Formalism.UG.cT (sigA X.B.I) C' - 1) = Jf X.B.I
    rw [Mk_cT]
    simp only [cT_sub', cT_cT, Formalism.UG.cT_one]
    rw [Matrix.mul_assoc, hNM, Matrix.mul_one]
  refine ⟨⟨g, hU⟩, ?_, ?_, ?_⟩
  · show ∀ x, x ∈ X.B.I.Lf ↔ Mk X.B.I b d (C - 1) (Formalism.UG.cT (sigA X.B.I) C' - 1) *ᵥ x ∈ X.B.I.Lf
    intro x
    refine ⟨fun hx => Mk_int hb hd _ _ hX hY hx, fun hx => ?_⟩
    have := Mk_int hb hd _ _ hX' hY' hx
    rwa [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec] at this
  · intro y hy
    exact Mk_fix _ _ (hfix y hy)
  · intro v
    ext i j
    have hBw : (fun l => hA X.B.I (b l) (X.bw j)) = 0 := funext fun l => by
      rw [← (hbd l).2.2.1, X.bw_w j, hA_smul_left, hA_smul_right, ← mul_assoc, sig_eta_ew hew, zero_mul]; rfl
    have hbwL : X.bw j ∈ X.B.I.Lf := (X.vectorsInLattice.2.2 j).1
    have hbwdL : X.bwd i ∈ X.B.I.Lf := (X.vectorsInLattice.2.2 i).2
    have hval : hA X.B.I (X.bwd i) (Mk X.B.I b d (C - 1) (Formalism.UG.cT (sigA X.B.I) C' - 1) *ᵥ X.bw j) =
        hA X.B.I (X.bwd i) (X.bw j) + ∑ l, (∑ m, (C - 1) l m * hA X.B.I (d m) (X.bw j)) *
          hA X.B.I (X.bwd i) (b l) := by
      simp only [Mk, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, rowM_mulVec, hBw,
        Matrix.mulVec_zero, add_zero, colM_mulVec, hA_add_right, hA_sum_smul]
      rfl
    show resT TR v (hA X.B.I (X.bwd i) (Mk X.B.I b d (C - 1) (Formalism.UG.cT (sigA X.B.I) C' - 1) *ᵥ X.bw j)) =
      resT TR v (C i j)
    have hi1 : ∀ m, hA X.B.I (d m) (X.bw j) ∈ IntAf X.B.I.F X.B.I.E := fun m => hA_int X.B.I (hd m) hbwL
    have hi2 : ∀ l, hA X.B.I (X.bwd i) (b l) ∈ IntAf X.B.I.F X.B.I.E := fun l => hA_int X.B.I hbwdL (hb l)
    have hin : ∀ l, (∑ m, (C - 1) l m * hA X.B.I (d m) (X.bw j)) ∈ IntAf X.B.I.F X.B.I.E := fun l =>
      Subring.sum_mem _ fun m _ => mul_mem (hX l m) (hi1 m)
    rw [hval, resT_add TR v (hA_int X.B.I hbwdL hbwL)
      (Subring.sum_mem _ fun l _ => mul_mem (hin l) (hi2 l)),
      resT_sum TR v _ (fun l => mul_mem (hin l) (hi2 l))]
    simp only [resT_mul TR v (hin _) (hi2 _), resT_sum TR v _ (fun m => mul_mem (hX _ m) (hi1 m)),
      resT_mul TR v (hX _ _) (hi1 _)]
    rw [resT_zmod TR v (hA_int X.B.I hbwdL hbwL) (i = j) (X.bw_dual i j)]
    have e2 : ∀ l, resT TR v (hA X.B.I (X.bwd i) (b l)) = if i = l then 1 else 0 := fun l =>
      resT_zmod TR v (hi2 l) (i = l) (hcong i l).1
    have e3 : ∀ m, resT TR v (hA X.B.I (d m) (X.bw j)) = if m = j then 1 else 0 := fun m =>
      resT_zmod TR v (hi1 m) (m = j) (hcong m j).2
    simp only [e2, e3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Matrix.sub_apply, resT_sub TR v (hC i j).1 (one_int i j), Matrix.one_apply]
    split_ifs
    · rw [resT_one]; ring
    · rw [resT_zero]; ring
end Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
