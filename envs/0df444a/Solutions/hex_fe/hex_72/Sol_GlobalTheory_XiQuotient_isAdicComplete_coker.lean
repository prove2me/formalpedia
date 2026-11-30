-- Prove2me | solution 1 for GlobalTheory.XiQuotient.isAdicComplete_coker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:56:46.347078+00:00
-- url     : https://prove2.me/submissions/b72589a7-4ca8-43ac-ad1b-133f9417c6c1

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Theorems.hex_ed.hex_a3.Thm_GlobalTheory_XiQuotient_isAdicComplete_iff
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {R : Type} [CommRing R] (π : R)
namespace GlobalTheory.XiQuotient
theorem _root_.solution {A Q : Type} [AddCommGroup A] [Module R A] [AddCommGroup Q]
    [Module R Q] (hA : IsAdicComplete (Ideal.span {π}) A) (hπ : ∀ x : A, π • x = 0 → x = 0)
    (f : A →ₗ[R] A) (g : A →ₗ[R] Q) (hg : Function.Surjective g)
    (hfg : ∀ x, g x = 0 ↔ ∃ y, f y = x)
    (hreg : ∀ x y : A, π • x = f y → ∃ y', y = π • y') :
    (∀ q : Q, π • q = 0 → q = 0) ∧ IsAdicComplete (Ideal.span {π}) Q := by
  obtain ⟨h1, h2⟩ := (isAdicComplete_iff π).1 hA
  have hstep : ∀ x y : A, π • x = f y → ∃ y', y = π • y' ∧ x = f y' := by
    intro x y h
    obtain ⟨y', rfl⟩ := hreg x y h
    refine ⟨y', rfl, sub_eq_zero.1 (hπ _ ?_)⟩
    rw [smul_sub, h, map_smul, sub_self]
  have hpow : ∀ (n : ℕ) (x y : A), π ^ n • x = f y → ∃ y', π ^ n • y' = y := by
    intro n
    induction n with
    | zero => intro x y _; exact ⟨y, by simp⟩
    | succ n ih =>
      intro x y h
      rw [pow_succ', mul_smul] at h
      obtain ⟨y', rfl, h'⟩ := hstep _ _ h
      obtain ⟨y'', rfl⟩ := ih _ _ h'
      exact ⟨y'', by rw [pow_succ', mul_smul]⟩
  refine ⟨fun q hq => ?_, (isAdicComplete_iff π).2 ⟨fun q hq => ?_, fun u hu => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hg q
    rw [← map_smul, hfg] at hq
    obtain ⟨y, hy⟩ := hq
    obtain ⟨y', -, h⟩ := hstep _ _ hy.symm
    exact (hfg x).2 ⟨y', h.symm⟩
  · obtain ⟨x, rfl⟩ := hg q
    have : ∀ n : ℕ, ∃ y z : A, f y = x - π ^ n • z := by
      intro n
      obtain ⟨w, hw⟩ := hq n
      obtain ⟨z, rfl⟩ := hg w
      obtain ⟨y, hy⟩ := (hfg (x - π ^ n • z)).1 (by rw [map_sub, map_smul, hw, sub_self])
      exact ⟨y, z, hy⟩
    choose y z hyz using this
    obtain ⟨L, hL⟩ := h2 y fun n => hpow n (π • z (n + 1) - z n) _ (by
      rw [map_sub, hyz, hyz, smul_sub, smul_smul, ← pow_succ]; abel)
    refine (hfg x).2 ⟨L, (sub_eq_zero.1 (h1 _ fun n => ?_)).symm⟩
    obtain ⟨w, hw⟩ := hL n
    refine ⟨z n + f w, ?_⟩
    rw [smul_add, ← map_smul, hw, map_sub, hyz]
    abel
  · choose z hz using hu
    choose z' hz' using fun n => hg (z n)
    obtain ⟨x₀, hx₀⟩ := hg (u 0)
    let x : ℕ → A := fun n => x₀ - ∑ i ∈ Finset.range n, π ^ i • z' i
    have hx : ∀ n, g (x n) = u n := by
      intro n
      induction n with
      | zero => simp [x, hx₀]
      | succ n ih =>
        have : x (n + 1) = x n - π ^ n • z' n := by
          simp only [x, Finset.sum_range_succ]; abel
        rw [this, map_sub, ih, map_smul, hz', hz]
        abel
    obtain ⟨L, hL⟩ := h2 x fun n => ⟨z' n, by simp only [x, Finset.sum_range_succ]; abel⟩
    refine ⟨g L, fun n => ?_⟩
    obtain ⟨w, hw⟩ := hL n
    exact ⟨g w, by rw [← map_smul, hw, map_sub, hx]⟩
end GlobalTheory.XiQuotient
