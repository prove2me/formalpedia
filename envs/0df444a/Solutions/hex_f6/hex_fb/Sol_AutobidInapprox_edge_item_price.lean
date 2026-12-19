-- Prove2me | solution 1 for AutobidInapprox.edge_item_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:53:32.349599+00:00
-- url     : https://prove2.me/submissions/2b2a0a89-f989-4402-a3c0-8f5b4b2295ac

import Mathlib

theorem solution {L : Type} [Fintype L] [Nonempty L] (ε M mE : ℝ) (hε : 0 < ε)
    (hM : 1 + ε ≤ M) (hmE : 1 ≤ mE) (c : L → ℝ)
    (hc : ∀ σ, (1 ≤ c σ ∧ c σ ≤ 1 + ε) ∨ c σ = M) :
    (∀ σ, c σ * (1 / M) < mE * (1 + ε)) ∧
    ((∃ σ, c σ = M) → Finset.univ.sup' Finset.univ_nonempty (fun σ => c σ * (1 / M)) = 1) ∧
    ((∀ σ, c σ ≠ M) →
      Finset.univ.sup' Finset.univ_nonempty (fun σ => c σ * (1 / M)) ≤ (1 + ε) / M) := by
  have hMpos : 0 < M := by linarith
  have hle : ∀ σ, c σ ≤ M := by
    intro σ; rcases hc σ with h | h
    · linarith [h.2]
    · exact h.le
  have hle1 : ∀ σ, c σ * (1 / M) ≤ 1 := by
    intro σ
    rw [mul_one_div, div_le_one hMpos]; exact hle σ
  refine ⟨fun σ => ?_, fun ⟨σ, hσ⟩ => ?_, fun hne => ?_⟩
  · have := hle1 σ
    nlinarith
  · apply le_antisymm
    · exact Finset.sup'_le _ _ fun τ _ => hle1 τ
    · refine le_trans ?_ (Finset.le_sup' (fun σ => c σ * (1 / M)) (Finset.mem_univ σ))
      simp only [hσ]; rw [mul_one_div, div_self hMpos.ne']
  · refine Finset.sup'_le _ _ fun τ _ => ?_
    rcases hc τ with h | h
    · rw [mul_one_div]; exact div_le_div_of_nonneg_right h.2 hMpos.le
    · exact absurd h (hne τ)
