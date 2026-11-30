-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_projOp_3481a6406e6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:24:20.732401+00:00
-- url     : https://prove2.me/submissions/761a2f92-3ce5-41f4-8d35-717bcfbd1417

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_26.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_of_ne_a309565ccf21
import Theorems.hex_e7.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_self_aba04919264c
import Theorems.hex_e2.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_mul_self_4c5c5414d833
import Theorems.hex_46.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_pair_0e958eebbce2
import Theorems.hex_5a.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_faceSign_congr_57b11a92c910
import Theorems.hex_ce.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_mem_293de974b8f0
import Theorems.hex_3e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_not_mem_8e82f9d38b04
import Theorems.hex_a7.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_setC_6c307ad8689e
import Theorems.hex_3d.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_of_good_9aa9a6c656ed
import Theorems.hex_bc.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_of_not_0c83cc6a2c70
import Theorems.hex_b3.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_good_5585c221903b
import Theorems.hex_a9.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558
import Theorems.hex_18.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_rem_2d0ce8ab1e65
import Theorems.hex_77.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_setC_b9a75d4093f7
import Theorems.hex_eb.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_rem_pair_2893c3557575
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
theorem _root_.solution (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {f : (∀ k, Finset (ι k)) → Ω} (hf : Supp y f) (T : Finset K)
    (I : ∀ k, Finset (ι k)) : dif y (projOp y c T f) I = projOp y c T (dif y f) I := by
  by_cases hI : Good y I
  swap
  · rw [dif_of_not hI, projOp_of_not (fun h => hI h.1)]
  rw [dif_of_good hI]
  by_cases hT : ∀ j ∈ T, (I j).card = 1
  · rw [projOp_of_good hI hT, dif_of_good (good_setC hc hI T)]
    have hcards : ∀ m, (I m).card = (setC c T I m).card := by
      intro m
      by_cases hm : m ∈ T
      · rw [setC_apply_mem hm, Finset.card_singleton, hT m hm]
      · rw [setC_apply_not_mem hm]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l ∈ T
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hT l hl)
      have h1 : projOp y c T f (rem I ⟨l, a⟩) = 0 := projOp_of_not fun h => by
        have := h.1.1 l
        rw [rem_apply_self, ha, Finset.erase_singleton] at this
        exact Finset.not_nonempty_empty this
      have h2 : f (rem (setC c T I) ⟨l, c l⟩) = 0 := hf _ fun h => by
        have := h.1 l
        rw [rem_apply_self, setC_apply_mem hl, Finset.erase_singleton] at this
        exact Finset.not_nonempty_empty this
      rw [ha, setC_apply_mem hl, Finset.sum_singleton, Finset.sum_singleton, h1, h2, smul_zero, smul_zero]
    · rw [setC_apply_not_mem hl]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [faceSign_congr i (setC_apply_not_mem hl).symm hcards]
      congr 1
      by_cases hne : ((I l).erase i).Nonempty
      · rw [projOp_of_good (good_rem hI hne) (fun j hj => by
          rw [rem_apply_of_ne i (fun e => hl (e ▸ hj))]; exact hT j hj), rem_setC i hl]
      · have hbad : ¬ Good y (rem (setC c T I) ⟨l, i⟩) := fun h => hne (by
          have := h.1 l
          rwa [rem_apply_self, setC_apply_not_mem hl] at this)
        rw [projOp_of_not (fun h => hne (by simpa [rem_apply_self] using h.1.1 l)), hf _ hbad]
  · obtain ⟨j, hjT, hj1⟩ : ∃ j ∈ T, (I j).card ≠ 1 := by
      by_contra hne
      exact hT fun j hj => by_contra fun h => hne ⟨j, hj, h⟩
    rw [projOp_of_not (fun h => hT h.2)]
    rw [Finset.sum_eq_single j]
    · by_cases h2 : (I j).card = 2
      · obtain ⟨a, b, hab, hIj⟩ := Finset.card_eq_two.1 h2
        have ha : a ∈ I j := by rw [hIj]; simp
        have hb : b ∈ I j := by rw [hIj]; simp
        have e1 := faceSign_pair hIj hab
        have e2 := faceSign_mul_self I j a
        have e3 : faceSign I j a + faceSign I j b = 0 := by
          linear_combination faceSign I j a * e1 - faceSign I j b * e2
        rw [hIj, Finset.sum_pair hab, projOp_rem_pair hI hjT ha h2, projOp_rem_pair hI hjT hb h2,
          ← add_smul, e3, zero_smul]
      · refine Finset.sum_eq_zero fun i hi => ?_
        rw [projOp_of_not, smul_zero]
        rintro ⟨-, h⟩
        have h3 := h j hjT
        rw [rem_apply_self, Finset.card_erase_of_mem hi] at h3
        have h4 := Finset.card_pos.2 ⟨i, hi⟩
        omega
    · intro l _ hl
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [projOp_of_not, smul_zero]
      rintro ⟨-, h⟩
      exact hj1 (by have := h j hjT; rwa [rem_apply_of_ne i (Ne.symm hl)] at this)
    · intro h; exact absurd (Finset.mem_univ j) h
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
