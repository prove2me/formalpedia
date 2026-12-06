-- Prove2me | solution 1 for Kyprianou.Ch09.Games.gameCutoffComparisonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:43:17.276767+00:00
-- url     : https://prove2.me/submissions/f5497a91-3a10-4cc0-b99c-e90e56798fb4

import Definitions.hex_8c.hex_2c.Def_Kyprianou_Ch09_GameCutoff

open Kyprianou.Ch09.Games
open scoped NNReal
set_option autoImplicit false

/-- At a finite cutoff, the customer contact equality gives the lower
inequality and the cancellation contact equality gives the upper
inequality. In the undecided branch evaluate both at the cutoff itself. -/
theorem solution (L H V : ℝ≥0 → ℝ) (τ σ : WithTop ℝ≥0) (n : ℕ) :
    let t := gameCap τ σ n
    (∀ U : ℝ≥0 → ℝ, cappedGamePayoff L H U τ σ n =
      if τ ≤ σ ∧ τ ≤ ↑(n : ℝ≥0) then L t
      else if σ < τ ∧ σ ≤ ↑(n : ℝ≥0) then H t
      else U t) ∧
    ((∀ t, L t ≤ V t) → (∀ s : ℝ≥0, σ = ↑s → V s = H s) →
      cappedGamePayoff L H L τ σ n ≤ V t) ∧
    ((∀ t, V t ≤ H t) → (∀ s : ℝ≥0, τ = ↑s → V s = L s) →
      V t ≤ cappedGamePayoff L H V τ σ n) := by
  intro t
  have ht : (t : WithTop ℝ≥0) = min (min τ σ) (↑(n : ℝ≥0) : WithTop ℝ≥0) := by
    change (gameCap τ σ n : WithTop ℝ≥0) = _
    unfold gameCap
    cases h : min τ σ with
    | top => simp
    | coe t => exact WithTop.coe_min _ _
  by_cases hτ : τ ≤ σ ∧ τ ≤ (↑(n : ℝ≥0) : WithTop ℝ≥0)
  · have hEq : (t : WithTop ℝ≥0) = τ := by
      rw [ht, min_eq_left hτ.1, min_eq_left hτ.2]
    rw [← hEq] at hτ
    have hR (U : ℝ≥0 → ℝ) : cappedGamePayoff L H U τ σ n = L t := by
      rw [cappedGamePayoff, ← hEq, if_pos hτ, WithTop.untopD_coe]
    refine ⟨?_, fun hL _ => ?_, fun _ hc => ?_⟩
    · intro U
      rw [hR U, ← hEq, if_pos hτ]
    · rw [hR L]; exact hL _
    · rw [hR V, hc t hEq.symm]
  · by_cases hσ : σ < τ ∧ σ ≤ (↑(n : ℝ≥0) : WithTop ℝ≥0)
    · have hEq : (t : WithTop ℝ≥0) = σ := by
        rw [ht, min_eq_right hσ.1.le, min_eq_left hσ.2]
      rw [← hEq] at hσ
      have hR (U : ℝ≥0 → ℝ) : cappedGamePayoff L H U τ σ n = H t := by
        rw [show cappedGamePayoff L H U τ σ n =
          (if σ < τ ∧ σ ≤ ↑(n : ℝ≥0) then H (σ.untopD 0) else U n) by
            rw [cappedGamePayoff, if_neg hτ]]
        rw [← hEq, if_pos hσ, WithTop.untopD_coe]
      refine ⟨?_, fun _ hc => ?_, fun hH _ => ?_⟩
      · intro U
        rw [hR U, if_neg hτ, ← hEq, if_pos hσ]
      · rw [hR L, hc t hEq.symm]
      · rw [hR V]; exact hH _
    · have h₁ : (↑(n : ℝ≥0) : WithTop ℝ≥0) ≤ min τ σ := by
        rcases le_or_gt τ σ with h|h
        · rw [min_eq_left h]
          exact le_of_lt (lt_of_not_ge fun h' => hτ ⟨h, h'⟩)
        · rw [min_eq_right h.le]
          exact le_of_lt (lt_of_not_ge fun h' => hσ ⟨h, h'⟩)
      have hEq : t = n := by
        apply WithTop.coe_inj.mp
        rw [ht, min_eq_right h₁]
      have hR (U : ℝ≥0 → ℝ) : cappedGamePayoff L H U τ σ n = U t := by
        rw [cappedGamePayoff, if_neg hτ, if_neg hσ, hEq]
      refine ⟨?_, fun hL _ => ?_, fun _ _ => ?_⟩
      · intro U
        rw [hR U, if_neg hτ, if_neg hσ]
      · rw [hR L]; exact hL _
      · rw [hR V]
