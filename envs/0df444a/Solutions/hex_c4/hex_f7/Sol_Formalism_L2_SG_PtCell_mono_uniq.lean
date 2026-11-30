-- Prove2me | solution 1 for Formalism.L2.SG.PtCell.mono_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T09:38:03.305782+00:00
-- url     : https://prove2.me/submissions/12af6ff7-bdb5-4ac1-a164-4ea2a4a2a3ae

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f4.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpUMul
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Theorems.hex_02.hex_dd.Thm_Formalism_L2_SG_PtCell_loU_det
import Theorems.hex_fa.hex_c5.Thm_Formalism_L2_SG_PtCell_upU_det
import Theorems.hex_92.hex_98.Thm_Formalism_L2_SG_PtCell_loU_mul
import Theorems.hex_c7.hex_4f.Thm_Formalism_L2_SG_PtCell_upU_mul
import Theorems.hex_6a.hex_c3.Thm_Formalism_L2_SG_PtCell_loU_inv
import Theorems.hex_fe.hex_71.Thm_Formalism_L2_SG_PtCell_upU_inv
import Theorems.hex_c7.hex_6e.Thm_Formalism_L2_SG_PtCell_eq_self_of_le
import Theorems.hex_f5.hex_3a.Thm_Formalism_L2_SG_PtCell_mul_mono_apply
import Theorems.hex_21.hex_31.Thm_Formalism_L2_SG_PtCell_mono_mul_apply
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PtCell
open Matrix
variable {K : Type*} [Field K] {N : ℕ}
namespace Formalism.L2.SG.PtCell
theorem _root_.solution {π ρ : Fin N → Fin N} (hπ : ∀ a, π (π a) = a) (hρ : ∀ a, ρ (ρ a) = a) {c d : Fin N → K}
    (hd : ∀ a, d a ≠ 0) {L₁ L₂ U₁ U₂ : Matrix (Fin N) (Fin N) K} (hL₁ : LoU L₁) (hL₂ : LoU L₂)
    (hU₁ : UpU U₁) (hU₂ : UpU U₂) (h : L₁ * mono π c * U₁ = L₂ * mono ρ d * U₂) : π = ρ ∧ c = d := by
  have hu1 : IsUnit U₁.det := by rw [upU_det hU₁]; exact isUnit_one
  have hu2 : IsUnit L₂.det := by rw [loU_det hL₂]; exact isUnit_one
  have key : L₂⁻¹ * L₁ * mono π c = mono ρ d * (U₂ * U₁⁻¹) := by
    have h' : L₁ * (mono π c * U₁) = L₂ * (mono ρ d * U₂) := by simpa only [Matrix.mul_assoc] using h
    have e1 : L₂⁻¹ * L₁ * mono π c = L₂⁻¹ * ((L₁ * (mono π c * U₁)) * U₁⁻¹) := by
      simp only [Matrix.mul_assoc, mul_nonsing_inv _ hu1, Matrix.mul_one]
    have e2 : L₂⁻¹ * ((L₂ * (mono ρ d * U₂)) * U₁⁻¹) = mono ρ d * (U₂ * U₁⁻¹) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc L₂⁻¹ L₂, nonsing_inv_mul _ hu2, Matrix.one_mul]
    rw [e1, h', e2]
  have hL := loU_mul (loU_inv hL₂) hL₁
  have hU := upU_mul hU₂ (upU_inv hU₁)
  have e : ∀ a b, (L₂⁻¹ * L₁) a (π b) * c (π b) = d a * (U₂ * U₁⁻¹) (ρ a) b := by
    intro a b
    have := congrFun (congrFun key a) b
    rwa [mul_mono_apply _ hπ, mono_mul_apply] at this
  have hle : ∀ a, π (ρ a) ≤ a := by
    intro a
    have h1 := e a (ρ a)
    rw [(hU (ρ a) (ρ a)).2 rfl, mul_one] at h1
    by_contra hlt
    push Not at hlt
    rw [(hL a (π (ρ a))).1 hlt, zero_mul] at h1
    exact hd a h1.symm
  have hinj : Function.Injective (fun a => π (ρ a)) := by
    intro a b hab
    have := congrArg π hab
    simp only [hπ] at this
    simpa [hρ] using congrArg ρ this
  have hid : ∀ a, π (ρ a) = a := eq_self_of_le hinj hle
  have hpr : π = ρ := by
    funext a
    have := congrArg π (hid a)
    rw [hπ] at this
    exact this.symm
  refine ⟨hpr, ?_⟩
  funext a
  have h2 := e a (π a)
  rw [hπ, (hL a a).2 rfl, one_mul, ← hpr, (hU (π a) (π a)).2 rfl, mul_one] at h2
  exact h2
end Formalism.L2.SG.PtCell
