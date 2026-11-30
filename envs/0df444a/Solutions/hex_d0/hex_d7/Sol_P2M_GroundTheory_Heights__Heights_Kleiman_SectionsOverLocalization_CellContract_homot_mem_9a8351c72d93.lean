-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_homot_mem_9a8351c72d93
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:54:44.625597+00:00
-- url     : https://prove2.me/submissions/a90a4827-a215-4dce-acf9-cdf2a535c53f

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_91.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_self_208fd6adf830
import Theorems.hex_7a.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_addC_apply_of_ne_e0f2e14243a2
import Theorems.hex_ce.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_mem_293de974b8f0
import Theorems.hex_3e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_not_mem_8e82f9d38b04
import Theorems.hex_8f.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_coneOp_of_good_6f998ec89b55
import Theorems.hex_dc.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_coneOp_of_not_60bad11343dc
import Theorems.hex_b3.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_good_5585c221903b
import Theorems.hex_a9.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558
import Theorems.hex_2b.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_addC_853e6c7feb18
import Theorems.hex_c7.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_G_fill_9790109bf6b7
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
variable (S : Type) [CommRing S] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {G : (∀ k, Finset (ι k)) → Submodule S Ω}
    (hins : ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → ∀ k,
      G (Function.update I k (insert (c k) (I k))) = G I)
    (hmono : ∀ I I' : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → (∀ k, I k ⊆ I' k) → CellMeets y I' →
      G I ≤ G I')
    {f : (∀ k, Finset (ι k)) → Ω} (hfG : ∀ J, f J ∈ G J) (J : ∀ k, Finset (ι k)) :
    homot y c f J ∈ G J := by
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases h : Good y J ∧ ∀ j ∈ Finset.univ.filter (· < k), (J j).card = 1
  · rw [projOp_of_good h.1 h.2]
    by_cases h' : Good y (setC c (Finset.univ.filter (· < k)) J) ∧
        c k ∉ setC c (Finset.univ.filter (· < k)) J k
    · rw [coneOp_of_good h'.1 h'.2]
      refine zsmul_mem ?_ _
      have hfill : G (fun j => insert (c j) (J j)) = G J := by
        have := G_fill S hins h.1.1 Finset.univ
        simpa using this
      rw [← hfill]
      refine hmono _ _ (good_addC hc h'.1 k).1 (fun l => ?_) (fun l j hj => ?_) (hfG _)
      · have hs : setC c (Finset.univ.filter (· < k)) J l ⊆ insert (c l) (J l) := by
          by_cases hl : l ∈ Finset.univ.filter (· < k)
          · rw [setC_apply_mem hl]; exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
          · rw [setC_apply_not_mem hl]; exact Finset.subset_insert _ _
        by_cases hlk : l = k
        · subst hlk; rw [addC_apply_self]; exact Finset.insert_subset (Finset.mem_insert_self _ _) hs
        · rw [addC_apply_of_ne c _ hlk]; exact hs
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hc l
        · exact h.1.2 l j hj
    · rw [coneOp_of_not h']; exact zero_mem _
  · rw [projOp_of_not h]; exact zero_mem _
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
