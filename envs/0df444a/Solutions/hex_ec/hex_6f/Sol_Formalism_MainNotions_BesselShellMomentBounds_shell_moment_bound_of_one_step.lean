-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.shell_moment_bound_of_one_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:11.318006+00:00
-- url     : https://prove2.me/submissions/4259e451-11c0-4841-ac0d-05cf63b12b5d

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_f0.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_ofReal_norm_sq
import Theorems.hex_41.hex_0e.Thm_Formalism_MainNotions_BesselShellMomentBounds_l1_distance_after_shifts_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_91.hex_bc.Thm_Formalism_HermitianLatticeCounting_Final_ExpansionTerms_mass_inequality_iteration
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (Ch Cg Cq C1 C2 : ℝ) (hSm : ShellSmooth D) (hst : ShellMomentOneStep D Ch Cg Cq C1 C2) :
    ShellMomentBound D Ch Cg Cq C1 C2 := by
  intro L lam0 ka b bv Bf μG μS νq P w j H q hq1 hq2
  have hε : L.ε = epsSH D.R := H.1.2.1
  have core := Formalism.HermitianLatticeCounting.Final.ExpansionTerms.mass_inequality_iteration (List (Fin (2 * D.R.rS + D.R.k + 1))) (Fin (2 * D.R.rS + D.R.k + 1))
    (fun l s => s :: l) List.length
    (fun q' l j' => shellMomentSupremum D Ch Cg lam0 L.u ka b bv q' (parAfter L.lam l) j')
    (ENNReal.ofReal (H1 D C2 b ka ^ 2)) q (j + 2 * q)
    (fun l s => by simp)
    (by
      intro l j'
      refine iSup_le fun L' => iSup_le fun Bf' => iSup_le fun μG' => iSup_le fun μS' => iSup_le fun νq' =>
        iSup_le fun P' => iSup_le fun w' => iSup_le fun h' => ?_
      obtain ⟨_, _, H'⟩ := h'
      obtain ⟨_, _, _, _, _, _, _, hnorm', hCay', hw', hw0'⟩ := H'
      have e := hnorm' w' (hSm L' P' j' hCay' w' hw')
      have e' : ∫⁻ x, (‖Bf' (L'.σ (Matrix.of x) w')‖₊ : ENNReal) ^ 2 ∂νq' = (‖w'‖₊ : ENNReal) ^ 2 := e
      unfold Emom
      simp only [mul_zero, pow_zero, ENNReal.ofReal_one, one_mul]
      rw [e', ofReal_norm_sq]
      exact ENNReal.inv_mul_le_one _)
    (by
      intro q' l j' hl hj'
      refine hst lam0 L.u ka b bv q' (parAfter L.lam l) j' ?_ ?_
      · have h1 := l1_distance_after_shifts_le L.lam lam0 l
        have h2 : ((l.length : ℝ) + 1) ≤ q := by exact_mod_cast hl
        rw [← hε]
        linarith
      · have h2 : ((j' : ℝ) + 2) ≤ (j : ℝ) + 2 * q := by exact_mod_cast hj'
        linarith)
    q [] j (by simp) le_rfl
  have hle : Emom L Bf νq w (fun g => ENNReal.ofReal (la D L 0 g ^ (2 * q))) ≤
      shellMomentSupremum D Ch Cg lam0 L.u ka b bv q (parAfter L.lam []) j := by
    unfold shellMomentSupremum
    exact le_iSup_of_le L <| le_iSup_of_le Bf <| le_iSup_of_le μG <| le_iSup_of_le μS <| le_iSup_of_le νq <|
      le_iSup_of_le P <| le_iSup_of_le w <| le_iSup_of_le ⟨rfl, rfl, H⟩ le_rfl
  refine le_trans hle (le_trans core (le_of_eq ?_))
  rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul]
end Formalism.MainNotions.BesselShellMomentBounds
