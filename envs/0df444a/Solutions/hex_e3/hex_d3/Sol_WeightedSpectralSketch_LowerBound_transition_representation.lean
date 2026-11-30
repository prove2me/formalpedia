-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.transition_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:27.34422+00:00
-- url     : https://prove2.me/submissions/69f132cd-6cd7-449d-b144-22dd5db8b37a

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Definitions.hex_63.hex_6a.Def_WeightedSpectralSketch_LowerBound_Reserve
import Theorems.hex_60.hex_a5.Thm_WeightedSpectralSketch_LowerBound_transition_rep
import Theorems.hex_3e.hex_52.Thm_WeightedSpectralSketch_LowerBound_transition_prob

open Matrix WeightedSpectralSketch.LowerBound

open Classical in
theorem solution {ℓ t s : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) (hℓe : Even ℓ) (ht : 0 < t)
    {R : Type*} [Fintype R] [DecidableEq R] (hR : Fintype.card R = ℓ * (t + s + 1)) {N : ℕ}
    (B : Matrix (Fin N) (EdgeSlot R) ℝ) (hB : IsIncidence B) (i j : Fin ℓ) (hij : i ≠ j) :
    1 - 8 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) - 4 * (t : ℝ) / (s + 1) ≤
      prob (fun σ : Fin ℓ × Fin (t + s + 1) ≃ R =>
        ReserveGood B σ i (spareX σ) ∧ ReserveGood B σ j (spareX σ) ∧
        ∃ f : {e : EdgeSlot R // e.1 ≠ querySym σ} → ℝ,
          rootStar B σ i (spareX σ) - rootStar B σ j (spareX σ) = ∑ e, f e • Bᵀ e.1 ∧
          (∀ e, f e ≠ 0 → IsWithin (reserveSet σ i) e.1 ∨ IsWithin (reserveSet σ j) e.1 ∨
            IsBetween (auxSet σ i) (reserveSet σ i ∪ reserveSet σ j) e.1) ∧
          (∑ e, if IsBetween (auxSet σ i) (reserveSet σ j) e.1 then f e ^ 2 else 0) ≤ 1 ∧
          (∑ e, if IsWithin (reserveSet σ i) e.1 ∨ IsWithin (reserveSet σ j) e.1
              then f e ^ 2 else 0) +
            (∑ e, if IsBetween (auxSet σ i) (reserveSet σ i) e.1 then f e ^ 2 else 0) ≤
            2 * (s : ℝ) + 1) := by
  refine le_trans (transition_prob hℓ hℓe ht hR B hB i j hij) ?_
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro σ hσ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  obtain ⟨f, h1, h2, h3, h4⟩ := transition_rep (by omega) B σ i j hσ
  refine ⟨hσ.2.1, hσ.2.2.1, f, h1, h2, h3, ?_⟩
  convert h4 using 3
