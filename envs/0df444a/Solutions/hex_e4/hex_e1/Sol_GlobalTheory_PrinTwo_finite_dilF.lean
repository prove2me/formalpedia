-- Prove2me | solution 1 for GlobalTheory.PrinTwo.finite_dilF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:06.253802+00:00
-- url     : https://prove2.me/submissions/c658a540-1ce2-4e9a-8a1c-b67464504265

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElement
import Theorems.hex_62.hex_c9.Thm_GlobalTheory_PrinTwo_dilF_eq_of_close
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo
theorem _root_.solution {Φ : k → ℂ} (r R : kˣ)
    (hLC : ∀ x y : k, valuation k y ≤ valuation k (r : k) → Φ (x + y) = Φ x)
    (hCS : ∀ x : k, valuation k (R : k) < valuation k x → Φ x = 0) :
    (dilF Φ '' {z : k | valuation k z = 1}).Finite := by
  set c : ValueGroupWithZero k := min (valuation k (r : k) * (valuation k (R : k))⁻¹) 1 with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    rcases min_choice (valuation k (r : k) * (valuation k (R : k))⁻¹) 1 with h | h <;> rw [h] <;> simp
  let U : k → Set k := fun z => {w : k | valuation k (w - z) < c}
  have hU : ∀ z ∈ {z : k | valuation k z ≤ 1}, U z ∈ nhds z := fun z _ =>
    (IsValuativeTopology.mem_nhds_iff').2 ⟨Units.mk0 c hc0, by
      intro w hw
      show valuation k (w - z) < c
      simpa using hw⟩
  obtain ⟨t, -, ht⟩ := (IsNonarchimedeanLocalField.isCompact_closedBall k 1).elim_nhds_subcover U hU
  refine ((t.finite_toSet).image (dilF Φ)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw' : valuation k w = 1 := hw
  have hmem : w ∈ ⋃ z ∈ t, U z := ht (le_of_eq hw')
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨z, hzt, hwz⟩ := hmem
  have hwz' : valuation k (w - z) < c := hwz
  have hz1 : valuation k z = 1 := by
    have h1 : valuation k (z - w) < valuation k w := by
      rw [hw', ← Valuation.map_neg, neg_sub]
      exact lt_of_lt_of_le hwz' (min_le_right _ _)
    exact (Valuation.map_eq_of_sub_lt (valuation k) h1).trans hw'
  refine ⟨z, hzt, ?_⟩
  exact (dilF_eq_of_close r R hLC hCS hz1 hw' (le_trans hwz'.le (min_le_left _ _))).symm
end GlobalTheory.PrinTwo
