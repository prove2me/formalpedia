-- Prove2me | solution 1 for GlobalTheory.Mom.Ex.isTensDec_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:23:24.242349+00:00
-- url     : https://prove2.me/submissions/098ca4d4-b303-4e14-85c6-86f7c2515ae5

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Theorems.hex_3b.hex_31.Thm_GlobalTheory_Mom_Ex_detRep_smooth
import Theorems.hex_54.hex_d7.Thm_GlobalTheory_Mom_Ex_detRep_dsigW
import Theorems.hex_84.hex_b3.Thm_GlobalTheory_Mom_Ex_idx_univ
import Theorems.hex_54.hex_46.Thm_GlobalTheory_Mom_Ex_minor_top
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
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
open GlobalTheory.Mom.Ex
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] subsingleton_idx_top
namespace GlobalTheory.Mom.Ex
theorem _root_.solution (P : Mat k r) (hP : IsUnit P.det) (μ : Fin (2 * r + k + 1) → ℝ) (hμ : 0 ≤ μ 0) :
    IsTensDec (detRep k r) false P (2 * r + k + 1) μ (fun _ y _ => y) (fun I x => x I) where
  ι_smooth := fun _ y _ _ => detRep_smooth μ y
  p_smooth := fun I x _ => detRep_smooth _ (x I)
  ι_lin := fun _ _ _ _ _ _ => rfl
  p_lin := fun _ _ _ _ _ _ => rfl
  ι_equiv := by
    intro I g _ y _
    funext J
    have hJ : J = I := Subsingleton.elim _ _
    subst hJ
    have hu : (Finset.univ : Finset (Idx k r (2 * r + k + 1))) = {J} := by
      ext K; simp [Subsingleton.elim K J]
    have hw : (μ + wtI false J) 0 = μ 0 + 1 := by simp [wtI, idx_univ J]
    have hd : (stdMat false P g).det = g.det := by
      simp only [stdMat, Bool.false_eq_true, if_false]
      exact Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det P).2 hP) g
    simp only [HRep.tens, hu, Finset.sum_singleton, minor_top, hd]
    have key : ∀ y : ℂ, g.det ^ ⌊(μ + wtI false J) 0⌋₊ * y = g.det * (g.det ^ ⌊μ 0⌋₊ * y) := fun y => by
      rw [hw, Nat.floor_add_one hμ]; ring
    exact key y
  sum_ι_p := by
    intro x _
    funext J
    have hu : (Finset.univ : Finset (Idx k r (2 * r + k + 1))) = {J} := by
      ext K; simp [Subsingleton.elim K J]
    simp [hu]
  p_ι_self := fun _ _ _ => rfl
  p_ι_ne := fun I J h => absurd (Subsingleton.elim I J) h
  ι_cont := by
    intro I J w _
    obtain ⟨c, hc⟩ := detRep_dsigW μ w
    refine ⟨‖c‖, [[]], by simp, fun v _ => ?_⟩
    have := hc v
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, dsigW]
    erw [this]
    exact (norm_mul c v).le
  p_cont := by
    intro I w _
    obtain ⟨c, hc⟩ := detRep_dsigW (μ + wtI false I) w
    refine ⟨‖c‖, [[]], by simp, fun x _ => ?_⟩
    have hu : (Finset.univ : Finset (Idx k r (2 * r + k + 1))) = {I} := by
      ext K; simp [Subsingleton.elim K I]
    have := hc (x I)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, dsigW, hu, Finset.sum_singleton]
    erw [this]
    exact (norm_mul c (x I)).le
end GlobalTheory.Mom.Ex
