-- Prove2me | solution 1 for GlobalTheory.Cont.IsExtAt.eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:22:52.121578+00:00
-- url     : https://prove2.me/submissions/68a54d24-fcfd-4846-bd31-41127208a96f

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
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


section
noncomputable section
namespace GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
namespace EqRight
end EqRight
namespace IsExtAt
private theorem isOpen_setOf_meromorphicAt (H : ℂ → ℂ) : IsOpen {x | MeromorphicAt H x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 := (hx : MeromorphicAt H x).eventually_analyticAt
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with y hy
  by_cases hyx : y = x
  · rw [hyx]
    exact hx
  · exact (hy hyx).meromorphicAt
private theorem isOpen_setOf_add_nonneg_real_mem {W : Set ℂ} {σ : ℝ} (hW : IsOpen W) (hσ : rightOf σ ⊆ W) :
    IsOpen {x : ℂ | ∀ t : ℝ, 0 ≤ t → x + t ∈ W} := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ σ + 1 < x.re + T :=
    ⟨|σ + 1 - x.re| + 1, by positivity, by linarith [le_abs_self (σ + 1 - x.re)]⟩
  have hK : IsCompact ((fun t : ℝ => x + t) '' Icc 0 T) :=
    isCompact_Icc.image (by fun_prop : Continuous fun t : ℝ => x + (t : ℂ))
  have hKW : (fun t : ℝ => x + t) '' Icc 0 T ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    exact hx t ht.1
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_thickening_subset_open hW hKW
  refine ⟨min δ 1, lt_min hδ one_pos, fun y hy t ht => ?_⟩
  rw [Metric.mem_ball] at hy
  rcases le_or_gt t T with htT | htT
  · apply hδW
    rw [Metric.mem_thickening_iff]
    refine ⟨x + t, ⟨t, ⟨ht, htT⟩, rfl⟩, ?_⟩
    rw [dist_add_right]
    exact lt_of_lt_of_le hy (min_le_left _ _)
  · apply hσ
    have h1 : |(y - x).re| ≤ ‖y - x‖ := Complex.abs_re_le_norm _
    rw [← dist_eq_norm, Complex.sub_re] at h1
    have h2 := abs_lt.mp (lt_of_le_of_lt h1 (lt_of_lt_of_le hy (min_le_right _ _)))
    simp only [mem_rightOf, Complex.add_re, Complex.ofReal_re]
    linarith [h2.1]
private theorem exists_isOpen_isMerExt_of_isExtAt (a : IsExtAt h s₀ H) : ∃ U, IsOpen U ∧ s₀ ∈ U ∧ IsMerExt h U H := by
  obtain ⟨U, hs, ⟨⟨σ, hσ⟩, hst⟩, hm, he⟩ := a
  have hUW : ∀ x ∈ U, ∀ t : ℝ, 0 ≤ t → x + t ∈ {x | MeromorphicAt H x} :=
    fun x hx t ht => hm _ (hst x hx t ht)
  have hσW : rightOf σ ⊆ {x | MeromorphicAt H x} := fun x hx => hm x (hσ hx)
  refine ⟨{x : ℂ | ∀ t : ℝ, 0 ≤ t → x + t ∈ {x | MeromorphicAt H x}},
    isOpen_setOf_add_nonneg_real_mem (isOpen_setOf_meromorphicAt H) hσW, hUW s₀ hs,
    ⟨⟨σ, fun x hx => hUW x (hσ hx)⟩, fun x hx t ht t' ht' => ?_⟩, fun x hx => ?_, he⟩
  · have := hx (t + t') (add_nonneg ht ht')
    rwa [Complex.ofReal_add, ← add_assoc] at this
  · simpa using hx 0 le_rfl
end IsExtAt
example : HolValueAt (fun s => ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s) 0 (-1 / 2) ∧
    PoleLE (fun s => ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s) 1 1 ∧ ResidueAt (fun s => ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s) 1 1 ∧
    ValueAt (fun s => ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s) 1 Real.eulerMascheroniConstant := by
  have h1 : Tendsto (fun s => (s - 1) ^ 1 * riemannZeta s) (𝓝[≠] 1) (𝓝 1) := by simpa using riemannZeta_residue_one
  have a := fun s => isMerExt_riemannZeta.isExtAt (mem_univ s)
  refine ⟨(a 0).holValueAt_iff.2 ?_, (a 1).poleLE_iff.2 ⟨1, h1⟩, (a 1).coeffAt_of_tendsto h1,
    _, a 1, Polynomial.X, by simp, by simpa using tendsto_riemannZeta_sub_one_div⟩
  exact riemannZeta_zero ▸ (differentiableAt_riemannZeta zero_ne_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
example : ValueAt (fun s => s⁻¹) 0 0 ∧ ∀ c, ¬ HolValueAt (fun s => s⁻¹) 0 c := by
  have a : IsExtAt (fun s : ℂ => s⁻¹) 0 fun s => s⁻¹ :=
    (isMerExt_self isRightDomain_univ fun s _ => (MeromorphicAt.id s).inv).isExtAt trivial
  exact ⟨⟨_, a, Polynomial.X, by simp, by simp⟩, fun c e => not_tendsto_atTop_of_tendsto_nhds (a.holValueAt_iff.1 e).norm
    (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero)⟩
end GlobalTheory.Cont
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
open GlobalTheory.Cont.IsExtAt
namespace GlobalTheory.Cont.IsExtAt
theorem _root_.solution (a : IsExtAt h s₀ H) : ∀ᶠ s in 𝓝 s₀, IsExtAt h s H := by
  obtain ⟨U, hU, hs, hm⟩ := exists_isOpen_isMerExt_of_isExtAt a
  filter_upwards [hU.mem_nhds hs] with s hs' using ⟨U, hs', hm⟩
end GlobalTheory.Cont.IsExtAt
