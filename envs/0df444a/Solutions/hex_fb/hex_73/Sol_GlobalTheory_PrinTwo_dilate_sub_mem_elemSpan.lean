-- Prove2me | solution 1 for GlobalTheory.PrinTwo.dilate_sub_mem_elemSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:54:10.901835+00:00
-- url     : https://prove2.me/submissions/6d82644a-6b09-42a2-944b-a7bec5ab6fec

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_6a.hex_23.Thm_GlobalTheory_PrinTwo_Dilation_exists_cover
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_PrinTwo_Dilation_pairwiseDisjoint_of_cover
import Theorems.hex_bd.hex_34.Thm_GlobalTheory_PrinTwo_Dilation_indicator_sub_ind_mem
import Theorems.hex_c9.hex_97.Thm_GlobalTheory_PrinTwo_Dilation_nabs_inv
import Theorems.hex_be.hex_5c.Thm_GlobalTheory_PrinTwo_Dilation_ind_mul_sub_mem
import Theorems.hex_b4.hex_08.Thm_GlobalTheory_PrinTwo_Dilation_indicator_ball_mul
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
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo
open Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo
theorem _root_.solution (Φ : k → ℂ) (hΦ : IsLC Φ) (hΦ' : IsCS Φ) (a : kˣ) :
    (fun x => Φ (a * x) - ((absPow k 1 a : ℂˣ) : ℂ)⁻¹ * Φ x) ∈ elemSpan k := by
  classical
  obtain ⟨r, hr⟩ := hΦ
  obtain ⟨R, hR⟩ := hΦ'
  let s : kˣ := if valuation k (r : k) ≤ valuation k (R : k) then r else R
  have hsr : valuation k (s : k) ≤ valuation k (r : k) := by
    by_cases h : valuation k (r : k) ≤ valuation k (R : k)
    · simp only [s, if_pos h, le_refl]
    · simp only [s, if_neg h]; exact (not_le.1 h).le
  have hsR : valuation k (s : k) ≤ valuation k (R : k) := by
    by_cases h : valuation k (r : k) ≤ valuation k (R : k)
    · simp only [s, if_pos h]; exact h
    · simp only [s, if_neg h, le_refl]
  obtain ⟨Q, hQ, hU⟩ := exists_cover s R hsR
  have hQ' : ∀ B ∈ Q, ∃ c : k, B = ball c s := fun B hB => by
    obtain ⟨c, -, h⟩ := hQ B hB; exact ⟨c, h⟩
  set α : ℂ := ((nabs k a⁻¹ : ℝ) : ℂ) with hαdef
  have hα : ((absPow k 1 a : ℂˣ) : ℂ)⁻¹ = α := by
    rw [val_absPow, Complex.cpow_one, hαdef, nabs_inv]; push_cast; rfl
  have hdec : Φ = ∑ B ∈ Q, B.indicator Φ := by
    funext x
    rw [Finset.sum_apply]
    refine Eq.trans ?_ (Finset.indicator_biUnion_apply Q id (pairwiseDisjoint_of_cover hQ') x)
    show Φ x = (⋃ B ∈ Q, B).indicator Φ x
    rw [← hU]
    by_cases hx : x ∈ ball (0 : k) R
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      apply hR
      have : ¬ valuation k (x - 0) ≤ valuation k (R : k) := hx
      rw [sub_zero] at this
      exact not_le.1 this
  let D : (k → ℂ) →ₗ[ℂ] (k → ℂ) := LinearMap.funLeft ℂ ℂ (fun x => (a : k) * x) - α • LinearMap.id
  have hD : ∀ f x, D f x = f ((a : k) * x) - α * f x := fun f x => rfl
  have hΨ : (fun x => Φ (a * x) - ((absPow k 1 a : ℂˣ) : ℂ)⁻¹ * Φ x) = D Φ := by
    funext x; rw [hD, hα]
  rw [hΨ, hdec, map_sum]
  refine Submodule.sum_mem _ fun B hB => ?_
  obtain ⟨c, rfl⟩ := hQ' B hB
  have hB : (ball c s).indicator Φ = Φ c • (ball c s).indicator (1 : k → ℂ) := by
    funext x
    by_cases hx : x ∈ ball c s
    · rw [Set.indicator_of_mem hx, Pi.smul_apply, Set.indicator_of_mem hx, Pi.one_apply, smul_eq_mul,
        mul_one]
      have := hr c (x - c) (le_trans hx hsr)
      rwa [add_sub_cancel] at this
    · rw [Set.indicator_of_notMem hx, Pi.smul_apply, Set.indicator_of_notMem hx, smul_zero]
  rw [hB, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hsplit : D ((ball c s).indicator 1) =
      ((ball (((a⁻¹ : kˣ) : k) * c) (a⁻¹ * s)).indicator (1 : k → ℂ) - ind (a⁻¹ * s)) +
        (ind (a⁻¹ * s) - α • ind s) - α • ((ball c s).indicator (1 : k → ℂ) - ind s) := by
    funext x
    rw [hD, indicator_ball_mul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsplit]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (indicator_sub_ind_mem _ _) (ind_mul_sub_mem _ _))
    (Submodule.smul_mem _ _ (indicator_sub_ind_mem _ _))
end GlobalTheory.PrinTwo
