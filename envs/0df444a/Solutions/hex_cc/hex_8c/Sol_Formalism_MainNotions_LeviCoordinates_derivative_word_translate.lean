-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.derivative_word_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:29:29.865508+00:00
-- url     : https://prove2.me/submissions/163196ac-401d-4656-82ca-a11c88ef4fef

import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Theorems.hex_a0.hex_a5.Thm_Formalism_MainNotions_LeviCoordinates_deriv_clm_comp_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2a.hex_39.Thm_Formalism_MainNotions_LeviCoordinates_exp_lie_algebra_mem_unitary
import Theorems.hex_48.hex_ea.Thm_Formalism_MainNotions_LeviCoordinates_mat_mul_mem_UH_Hpk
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (σ : CayleySignature.Mat k r → (H →L[ℂ] H))
  (hmul : ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∀ y ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), σ (x * y) = (σ x).comp (σ y))
  (hone : σ 1 = 1)
include hmul hone
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {a ai : CayleySignature.Mat k r} (ha : a ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r))
    (hai : ai ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) (h1 : a * ai = 1)
    (w : List (CayleySignature.Mat k r)) (hw : ∀ X ∈ w, InLieHpk k r X) (v : H) :
    dsigW (k := k) (r := r) σ w (σ ai v) = σ ai (dsigW (k := k) (r := r) σ (w.map fun X => a * X * ai) v) := by
  have h2 : ai * a = 1 := mul_eq_one_comm.1 h1
  have hinv : ∀ y, σ a (σ ai y) = y := fun y => by
    have := hmul a ha ai hai
    rw [h1, hone] at this
    have e := congrArg (fun T : H →L[ℂ] H => T y) this
    exact e.symm
  induction w with
  | nil => rfl
  | cons X w ih =>
    have ihw := ih (fun Y hY => hw Y (List.mem_cons_of_mem _ hY))
    have hX := hw X List.mem_cons_self
    show dsig σ X (dsigW σ w (σ ai v)) = σ ai (dsig σ (a * X * ai) (dsigW σ (w.map fun X => a * X * ai) v))
    rw [ihw]
    unfold dsig
    rw [← deriv_clm_comp_zero (σ ai) (σ a) hinv]
    congr 1
    funext t
    have hu : IsUnit a := ⟨⟨a, ai, h1, h2⟩, rfl⟩
    have hainv : a⁻¹ = ai := Matrix.inv_eq_right_inv h1
    have e1 : NormedSpace.exp ((t : ℂ) • (a * X * ai)) = a * NormedSpace.exp ((t : ℂ) • X) * ai := by
      have := Matrix.exp_conj a ((t : ℂ) • X) hu
      rw [hainv] at this
      rw [← this]
      congr 1
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have hE := exp_lie_algebra_mem_unitary k r X hX t
    have e2 : NormedSpace.exp ((t : ℂ) • X) * ai = ai * (a * NormedSpace.exp ((t : ℂ) • X) * ai) := by
      calc NormedSpace.exp ((t : ℂ) • X) * ai = (ai * a) * NormedSpace.exp ((t : ℂ) • X) * ai := by
            rw [h2, Matrix.one_mul]
        _ = ai * (a * NormedSpace.exp ((t : ℂ) • X) * ai) := by simp only [Matrix.mul_assoc]
    set y := dsigW (k := k) (r := r) σ (w.map fun X => a * X * ai) v
    have e3 : σ (NormedSpace.exp ((t : ℂ) • X)) (σ ai y) = σ (NormedSpace.exp ((t : ℂ) • X) * ai) y := by
      rw [hmul _ hE _ hai]; rfl
    have e4 : σ ai (σ (a * NormedSpace.exp ((t : ℂ) • X) * ai) y) =
        σ (ai * (a * NormedSpace.exp ((t : ℂ) • X) * ai)) y := by
      rw [hmul _ hai _ (mat_mul_mem_UH_Hpk (mat_mul_mem_UH_Hpk ha hE) hai)]; rfl
    rw [e3, e1, e4, ← e2]
end Formalism.MainNotions.LeviCoordinates
