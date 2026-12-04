-- Prove2me | solution 1 for Formalism.L2.KerInert.SharpPolyP.sp_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:54:08.80797+00:00
-- url     : https://prove2.me/submissions/a8a7539e-73f5-4c0d-87b5-c03c30af163b

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Theorems.hex_ee.hex_ab.Thm_Formalism_L2_KerInert_SharpPolyP_sp_eval_frDet
import Theorems.hex_47.hex_34.Thm_Formalism_L2_KerInert_SharpPolyP_sp_wt
import Theorems.hex_81.hex_5d.Thm_Formalism_L2_KerInert_SharpPolyP_sp_dvd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP
open Formalism.L2.Ker Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.KerInert.SharpPolyP.Det
variable {ι : Type} [Fintype ι] {a : ℕ}
namespace Formalism.L2.KerInert.SharpPolyP
theorem _root_.solution (ν : ι → Fin a → ℕ) (F : (ι → Matrix (Fin a) (Fin a) ℂ) → ℂ)
    (hF : ∀ x β, (∀ τ, (x τ).det ≠ 0) → IsBor β → F (fun τ => x τ * β τ) = (∏ τ, ∏ r, β τ r r ^ ν τ r) * F x) :
    ∀ (N : ℕ) (K : ι → ℕ) (P : Pol ℂ ι a), ∑ τ, K τ = N →
      (∀ x, (∀ τ, (x τ).det ≠ 0) → eval (pt x) P = F x * ∏ τ, (x τ).det ^ K τ) →
      ∃ Q : Pol ℂ ι a, ∀ x, (∀ τ, (x τ).det ≠ 0) → F x = eval (pt x) Q := by
  classical
  intro N
  induction N with
  | zero =>
    intro K P hK hP
    refine ⟨P, fun x hx => ?_⟩
    have hK0 : ∀ τ, K τ = 0 := fun τ => (Finset.sum_eq_zero_iff.1 hK) τ (Finset.mem_univ τ)
    rw [hP x hx]
    simp [hK0]
  | succ N ih =>
    intro K P hK hP
    obtain ⟨τ0, hτ0⟩ : ∃ τ0, 1 ≤ K τ0 := by
      by_contra h
      push Not at h
      have : ∑ τ, K τ = 0 := Finset.sum_eq_zero fun τ _ => by have := h τ; omega
      omega
    have hw := sp_wt ν F hF K P hP
    have hdvd := sp_dvd (fun τ r => ν τ r + K τ) P (fun x β hβ => hw x β hβ) τ0 (fun r => by omega)
    obtain ⟨P', rfl⟩ := hdvd
    apply ih (Function.update K τ0 (K τ0 - 1)) P'
    · have h1 := Finset.add_sum_erase Finset.univ K (Finset.mem_univ τ0)
      have h2 := Finset.add_sum_erase Finset.univ (Function.update K τ0 (K τ0 - 1)) (Finset.mem_univ τ0)
      have h3 : ∑ τ ∈ univ.erase τ0, Function.update K τ0 (K τ0 - 1) τ = ∑ τ ∈ univ.erase τ0, K τ :=
        Finset.sum_congr rfl fun τ hτ => Function.update_of_ne (Finset.ne_of_mem_erase hτ) _ _
      rw [Function.update_self] at h2
      omega
    · intro x hx
      have := hP x hx
      rw [map_mul, sp_eval_frDet] at this
      have hsplit : ∏ τ, (x τ).det ^ K τ = (x τ0).det * ∏ τ, (x τ).det ^ Function.update K τ0 (K τ0 - 1) τ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ0),
          ← Finset.mul_prod_erase _ (fun τ => (x τ).det ^ Function.update K τ0 (K τ0 - 1) τ) (Finset.mem_univ τ0)]
        have h3 : ∏ τ ∈ univ.erase τ0, (x τ).det ^ Function.update K τ0 (K τ0 - 1) τ = ∏ τ ∈ univ.erase τ0, (x τ).det ^ K τ :=
          Finset.prod_congr rfl fun τ hτ => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ)]
        rw [h3, Function.update_self, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hτ0]
      rw [hsplit] at this
      apply mul_left_cancel₀ (hx τ0)
      rw [this]
      ring
end Formalism.L2.KerInert.SharpPolyP
