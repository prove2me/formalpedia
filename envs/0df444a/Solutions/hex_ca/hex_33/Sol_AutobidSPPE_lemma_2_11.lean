-- Prove2me | solution 1 for AutobidSPPE.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:34:30.333344+00:00
-- url     : https://prove2.me/submissions/61bc104c-f4e2-4eff-8809-05f40d5af109

import Mathlib
import Definitions.hex_07.hex_8e.Def_AutobidSPPE_Lib_Dyn
open AutobidSPPE

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (tie : TieRule n) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ v : Fin n → ℝ,
      (∀ j : Fin n, k ≤ j.val → endpointFloor vbar ρ j ≤ v j ∧ v j ≤ vbar j) →
      ∃! z : Fin n → ℝ, IsCondEq vbar ρ k z ∧ ∀ j : Fin n, k ≤ j.val → z j = v j) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ L : ℝ, ∀ y z : Fin n → ℝ,
      IsCondEq vbar ρ k y → IsCondEq vbar ρ k z →
      ‖fun j : {j : Fin n // j.val < k} => y j - z j‖ ≤
        L * ‖fun j : {j : Fin n // k ≤ j.val} => y j - z j‖) ∧
    (∀ α β : Fin n → ℝ, IsBayesianSPPE vbar ρ tie α → IsBayesianSPPE vbar ρ tie β → α = β) := by
  have hv2 : ∀ i, 0 < vbar i ∧ vbar i ≤ vbar i := fun i => ⟨hvbar i, le_rfl⟩
  refine ⟨fun k _ hk v hv => condEq_EU hn vbar vbar ρ hv2 hρ k hk v hv, fun k _ hk => ?_, fun α β hα hβ => ?_⟩
  · rcases lt_or_eq_of_le hk with hlt | heq
    · exact ⟨Lp vbar ρ, fun y z hy hz => condEq_lip hn vbar vbar ρ hv2 hρ k hlt y z hy hz⟩
    · subst heq
      refine ⟨0, fun y z hy hz => ?_⟩
      obtain ⟨w, -, hu⟩ := condEq_EU hn vbar vbar ρ hv2 hρ k le_rfl 0
        (fun j hj => absurd j.isLt (by omega))
      have h1 := hu y ⟨hy, fun j hj => absurd j.isLt (by omega)⟩
      have h2 := hu z ⟨hz, fun j hj => absurd j.isLt (by omega)⟩
      have : y = z := h1.trans h2.symm
      subst this
      have h0 : (fun j : {j : Fin k // j.val < k} => y j - y j) = 0 := by funext j; simp
      rw [h0, norm_zero, zero_mul]
  · obtain ⟨hα1, hα2⟩ := FD2.sppe_condEq hn vbar ρ hvbar hρ tie α hα
    obtain ⟨hβ1, hβ2⟩ := FD2.sppe_condEq hn vbar ρ hvbar hρ tie β hβ
    obtain ⟨w, -, hu⟩ := condEq_EU hn vbar vbar ρ hv2 hρ n le_rfl 0
      (fun j hj => absurd j.isLt (by omega))
    have h1 := hu _ ⟨hα2, fun j hj => absurd j.isLt (by omega)⟩
    have h2 := hu _ ⟨hβ2, fun j hj => absurd j.isLt (by omega)⟩
    have hyy := h1.trans h2.symm
    funext i
    have := congrFun hyy i
    exact mul_left_cancel₀ (hvbar i).ne' this
