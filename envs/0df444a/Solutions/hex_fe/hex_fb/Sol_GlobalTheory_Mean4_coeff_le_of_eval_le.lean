-- Prove2me | solution 1 for GlobalTheory.Mean4.coeff_le_of_eval_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:51:41.456754+00:00
-- url     : https://prove2.me/submissions/f966ddb7-4e8f-4c7f-8098-e22d96702eee

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfIsOpen
import Theorems.hex_00.hex_ff.Thm_GlobalTheory_Mean4_mvPolynomial_eq_zero_of_isOpen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open MvPolynomial
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) (U : Set (σ → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MvPolynomial σ ℝ) (e : ℝ), P.totalDegree ≤ d →
      (∀ x ∈ U, |eval x P| ≤ e) → ∀ m, |P.coeff m| ≤ C * e := by
  let V := restrictTotalDegree σ ℝ d
  let ev : (σ → ℝ) → (V →ₗ[ℝ] ℝ) := fun x => (aeval x).toLinearMap ∘ₗ V.subtype
  have hev : ∀ x (P : V), ev x P = eval x (P : MvPolynomial σ ℝ) := fun x P => by
    simp [ev]
  have hspan : Submodule.span ℝ (ev '' U) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero (fun z hz => ?_)
    by_contra hc
    push Not at hc
    refine hz (Subtype.ext (mvPolynomial_eq_zero_of_isOpen hU hne _ fun x hx => ?_))
    rw [← hev]
    exact hc _ ⟨x, hx, rfl⟩
  have key : ∀ φ : V →ₗ[ℝ] ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : V) (e : ℝ),
      (∀ x ∈ U, |eval x (P : MvPolynomial σ ℝ)| ≤ e) → |φ P| ≤ C * e := by
    intro φ
    have hφ : φ ∈ Submodule.span ℝ (ev '' U) := hspan ▸ Submodule.mem_top
    induction hφ using Submodule.span_induction with
    | mem φ h =>
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨1, zero_le_one, fun P e he => by rw [hev, one_mul]; exact he x hx⟩
    | zero => exact ⟨0, le_rfl, fun P e _ => by simp⟩
    | add φ ψ _ _ h1 h2 =>
      obtain ⟨C, hC, h1⟩ := h1
      obtain ⟨D, hD, h2⟩ := h2
      refine ⟨C + D, add_nonneg hC hD, fun P e he => ?_⟩
      rw [LinearMap.add_apply, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (h1 P e he) (h2 P e he))
    | smul a φ _ h1 =>
      obtain ⟨C, hC, h1⟩ := h1
      refine ⟨|a| * C, mul_nonneg (abs_nonneg a) hC, fun P e he => ?_⟩
      rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 P e he) (abs_nonneg a)
  choose c hc0 hc using fun m : σ →₀ ℕ => key (lcoeff ℝ m ∘ₗ V.subtype)
  let S : Finset (σ →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => d)
  refine ⟨∑ m ∈ S, c m, Finset.sum_nonneg fun m _ => hc0 m, fun P e hd he m => ?_⟩
  have he0 : 0 ≤ e := by
    obtain ⟨x, hx⟩ := hne
    exact (abs_nonneg _).trans (he x hx)
  by_cases hm : m ∈ P.support
  · have hmS : m ∈ S := by
      refine Finset.mem_Iic.2 fun i => ?_
      exact (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hd)
    have := hc m ⟨P, (mem_restrictTotalDegree σ d P).2 hd⟩ e he
    refine this.trans (mul_le_mul_of_nonneg_right ?_ he0)
    exact Finset.single_le_sum (fun m _ => hc0 m) hmS
  · rw [notMem_support_iff.1 hm, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun m _ => hc0 m) he0
end GlobalTheory.Mean4
