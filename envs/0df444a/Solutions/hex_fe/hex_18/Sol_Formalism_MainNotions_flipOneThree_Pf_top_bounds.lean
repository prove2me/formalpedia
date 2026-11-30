-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.top_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:23:24.878143+00:00
-- url     : https://prove2.me/submissions/5631fdec-b650-4dc7-a7bc-8476ca0362d0

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
import Theorems.hex_b6.hex_bb.Thm_Formalism_MainNotions_flipOneThree_Pf_weylDim_add_const
import Theorems.hex_3d.hex_d9.Thm_Formalism_MainNotions_flipOneThree_Pf_cwt_lower
import Theorems.hex_8d.hex_0c.Thm_Formalism_CountingSumsFrames_cwt_bound
import Theorems.hex_45.hex_d0.Thm_Formalism_CountingSumsFrames_weylDim_pos_of_antitone
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (mm P Q ccl : ℕ) (lam : Fin (mm + 2) → ℤ) (hanti : Antitone lam) (h0 : lam 0 = (P : ℤ) + ccl)
    (hl : lam (Fin.last (mm + 1)) = -(Q : ℤ) - ccl) (hmid : ∀ j : Fin mm, |lam j.castSucc.succ| ≤ ccl)
    (t : ℝ) (ht : 0 ≤ t) (hP : ((2 * ccl : ℕ) : ℝ) ≤ t * P) (hQ : ((2 * ccl : ℕ) : ℝ) ≤ t * Q) :
    0 < (weylDim mm (fun j => lam j.castSucc.succ) : ℝ) ∧
    (weylDim mm (fun j => lam j.castSucc.succ) : ℝ) * (weylDim (mm + 2) (hwt mm P Q) : ℝ) ≤
      (weylDim (mm + 2) lam : ℝ) ∧
    (weylDim (mm + 2) lam : ℝ) ≤ (1 + t) ^ (2 * mm + 1) *
      ((weylDim mm (fun j => lam j.castSucc.succ) : ℝ) * (weylDim (mm + 2) (hwt mm P Q) : ℝ)) := by
  set μ : Fin mm → ℤ := fun j => lam j.castSucc.succ + ccl with hμdef
  have hlam : (fun i => lam i + (ccl : ℤ)) = cwt mm P (2 * ccl) Q μ := by
    funext i
    unfold cwt
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero, h0]
      push_cast
      ring
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.cons_succ, Fin.snoc_last]
        simp only [Fin.succ_last, hl]
        ring
      · simp only [Fin.cons_succ, Fin.snoc_castSucc, hμdef]
  have hw : weylDim (mm + 2) lam = weylDim (mm + 2) (cwt mm P (2 * ccl) Q μ) := by
    rw [← hlam, weylDim_add_const]
  have hm : weylDim mm (fun j => lam j.castSucc.succ) = weylDim mm μ :=
    (weylDim_add_const mm (fun j => lam j.castSucc.succ) ccl).symm
  have hμa : Antitone μ := by
    intro i j hij
    have := hanti (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hij))
    simp only [hμdef]
    linarith
  have hμ0 : ∀ i, 0 ≤ μ i ∧ μ i ≤ ((2 * ccl : ℕ) : ℤ) := fun i => by
    have := abs_le.mp (hmid i)
    simp only [hμdef]
    push_cast
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    exact_mod_cast weylDim_pos_of_antitone mm μ hμa
  · rw [hm, hw]
    exact cwt_lower mm P (2 * ccl) Q μ hμa hμ0
  · rw [hm, hw]
    exact (cwt_bound mm P (2 * ccl) Q μ hμa hμ0 t ht hP hQ).2
end Formalism.MainNotions.flipOneThree.Pf
