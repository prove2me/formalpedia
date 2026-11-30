-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.CiiiGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:41.329919+00:00
-- url     : https://prove2.me/submissions/a13fdcd2-27e6-4e3e-b732-e73438a9195a

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_2b.hex_7a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_frac_of_place
import Theorems.hex_1c.hex_9b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_mul
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_f1.hex_94.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_prod_units
import Theorems.hex_53.hex_ea.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_zpow
import Theorems.hex_96.hex_4d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_sum
import Theorems.hex_7d.hex_85.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_mono
import Theorems.hex_d7.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGe_smul
import Theorems.hex_d2.hex_c0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_negOnePow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (v : X.Pl) (u mh : ℕ → X.G.Kf) (j : ℕ) (hu : ∀ l ∈ Icc 1 (j + 1), X.vEqK (u l) 0)
    (hc : ∀ l ≤ X.G.P.r, X.vGeK (X.cl v mh (j + 1) l) 0)
    (hcr : X.vGeK (X.cl v mh (j + 1) X.G.P.r) (X.alEven v)) (B : ℝ)
    (hB : ∀ i ∈ Icc 1 X.G.P.r, ∀ G ∈ X.Int j, X.vGe (j + 1) (X.Tt v i (j + 1) (X.Kz j G)) B)
    (hA : ∀ G ∈ X.Int j, X.vGe (j + 1) (X.Kz j G) (B - X.alEven v)) :
    ∀ G ∈ X.Int j, X.vGe (j + 1) (X.Zop v u mh (j + 1) (X.Kz j G)) B := by
  intro G hG
  have hfr := frac_of_place X v
  obtain ⟨_, _, he, _⟩ := vEqK.rep X hfr (hu (j + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩))
  have hU : ∀ i : ℕ, X.vGeK ((∏ l ∈ Icc 1 (j + 1), u l) ^ (-(i : ℤ))) 0 := by
    intro i
    have h1 : X.vEqK (∏ l ∈ Icc 1 (j + 1), u l) 0 := vEqK_prod_units X hfr he _ _ hu
    have h2 := (vEqK_zpow X hfr h1 (-(i : ℤ))).1
    simpa using h2
  unfold Sys.Zop
  refine vGe_sum X _ _ fun l hl => ?_
  have hl' : l ≤ X.G.P.r := Nat.lt_succ_iff.1 (mem_range.1 hl)
  unfold Sys.Ttu
  rcases eq_or_lt_of_le hl' with rfl | hlt
  · have h0 : X.Tt v (X.G.P.r - X.G.P.r) (j + 1) (X.Kz j G) = X.Kz j G := by
      unfold Sys.Tt
      rw [if_pos (Nat.sub_self _)]
    rw [h0]
    have h := vGe_smul X hfr (vGeK_mul X hfr (vGeK_negOnePow X X.G.P.r) hcr)
      (vGe_smul X hfr (hU (X.G.P.r - X.G.P.r)) (hA G hG))
    refine vGe_mono X hfr (le_of_eq ?_) h
    ring
  · have h := vGe_smul X hfr (vGeK_mul X hfr (vGeK_negOnePow X l) (hc l hl'))
      (vGe_smul X hfr (hU (X.G.P.r - l))
        (hB (X.G.P.r - l) (mem_Icc.2 ⟨by omega, Nat.sub_le _ _⟩) G hG))
    refine vGe_mono X hfr (le_of_eq ?_) h
    ring
end Formalism.MainNotions.FormalGroupSystem.Pf
