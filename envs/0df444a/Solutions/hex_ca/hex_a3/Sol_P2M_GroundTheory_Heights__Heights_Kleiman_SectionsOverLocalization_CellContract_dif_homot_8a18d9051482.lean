-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_homot_8a18d9051482
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:39.686334+00:00
-- url     : https://prove2.me/submissions/039e1ac4-b6a4-46c3-8c31-0fc6b7af3fd2

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_cb.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_telescope_f73b804d731a
import Theorems.hex_ea.hex_38.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_supp_coneOp_82b16f4c6b73
import Theorems.hex_1b.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_coneOp_2f5ad1e9baf6
import Theorems.hex_f3.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_projOp_3481a6406e6e
import Theorems.hex_32.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_projOp_d71e83193575
import Theorems.hex_04.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_sub_f29891664221
import Theorems.hex_14.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_empty_2e0e705ecccc
import Theorems.hex_f3.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_univ_7b95e52dd5d2
import Theorems.hex_0d.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_sum_fbf18d98f707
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
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
theorem _root_.solution (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {f : (∀ k, Finset (ι k)) → Ω} (hf : Supp y f)
    (h0 : ∀ J, dif y f J = 0) (I : ∀ k, Finset (ι k)) (hpos : ∃ j, (I j).card ≠ 1) :
    dif y (homot y c f) I = f I := by
  have hcone : ∀ k, dif y (coneOp y c k f) = fun J => f J - projOp y c {k} f J := by
    intro k
    funext J
    have h := dif_coneOp hc hf k J
    have hz : coneOp y c k (dif y f) J = 0 := by
      rw [show dif y f = fun _ => 0 from funext h0]
      unfold coneOp
      split_ifs <;> simp
    rwa [hz, add_zero] at h
  have hterm : ∀ k, dif y (projOp y c (Finset.univ.filter (· < k)) (coneOp y c k f)) I =
      projOp y c (Finset.univ.filter (· < k)) f I - projOp y c (Finset.univ.filter (· ≤ k)) f I := by
    intro k
    have hins : insert k (Finset.univ.filter (· < k)) = Finset.univ.filter (· ≤ k) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim (fun e => e ▸ le_rfl) le_of_lt, fun h => (eq_or_lt_of_le h).imp id id⟩
    rw [dif_projOp hc (supp_coneOp k f), hcone k, projOp_sub,
      projOp_projOp hc f _ (by simp), hins]
  unfold homot
  rw [dif_sum, Finset.sum_congr rfl fun k _ => hterm k]
  refine (telescope (fun T => projOp y c T f I) Finset.univ).trans ?_
  show projOp y c ∅ f I - projOp y c Finset.univ f I = f I
  rw [projOp_empty hf, projOp_univ f hpos, sub_zero]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
