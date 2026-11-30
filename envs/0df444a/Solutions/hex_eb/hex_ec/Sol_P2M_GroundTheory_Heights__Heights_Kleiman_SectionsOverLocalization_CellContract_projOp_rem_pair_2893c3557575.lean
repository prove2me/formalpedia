-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_rem_pair_2893c3557575
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:12:35.990911+00:00
-- url     : https://prove2.me/submissions/d33a0734-8e1b-46fc-9f25-454a518ccae8

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
import Theorems.hex_26.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_of_ne_a309565ccf21
import Theorems.hex_e7.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_rem_apply_self_aba04919264c
import Theorems.hex_ce.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_mem_293de974b8f0
import Theorems.hex_3e.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_setC_apply_not_mem_8e82f9d38b04
import Theorems.hex_b3.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_good_5585c221903b
import Theorems.hex_a9.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_of_not_df816e5ef558
import Theorems.hex_18.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_rem_2d0ce8ab1e65

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {f : (∀ k, Finset (ι k)) → Ω} {I : ∀ k, Finset (ι k)}
    (hI : Good y I) {T : Finset K} {j : K} (hj : j ∈ T) {i : ι j} (hi : i ∈ I j) (h2 : (I j).card = 2) :
    projOp y c T f (rem I ⟨j, i⟩) = if (∀ m ∈ T, m ≠ j → (I m).card = 1) then f (setC c T I) else 0 := by
  have hcard : (rem I ⟨j, i⟩ j).card = 1 := by rw [rem_apply_self, Finset.card_erase_of_mem hi, h2]
  have hne : ((I j).erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi, h2]; norm_num
  have hset : setC c T (rem I ⟨j, i⟩) = setC c T I := by
    funext m
    by_cases hm : m ∈ T
    · rw [setC_apply_mem hm, setC_apply_mem hm]
    · rw [setC_apply_not_mem hm, setC_apply_not_mem hm, rem_apply_of_ne i (fun e => hm (by rw [e]; exact hj))]
  by_cases hT : ∀ m ∈ T, m ≠ j → (I m).card = 1
  · rw [if_pos hT, projOp_of_good (good_rem hI hne), hset]
    intro m hm
    by_cases hmj : m = j
    · subst hmj; exact hcard
    · rw [rem_apply_of_ne i hmj]; exact hT m hm hmj
  · rw [if_neg hT, projOp_of_not]
    rintro ⟨-, h⟩
    apply hT
    intro m hm hmj
    have := h m hm
    rwa [rem_apply_of_ne i hmj] at this
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
