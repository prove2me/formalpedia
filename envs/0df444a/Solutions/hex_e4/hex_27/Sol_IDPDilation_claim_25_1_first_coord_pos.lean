-- Prove2me | solution 1 for IDPDilation.claim_25_1_first_coord_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:51:51.798129+00:00
-- url     : https://prove2.me/submissions/8eb6490f-852b-48e7-bd1b-7742640a0c68

import Mathlib



theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hl : ∀ j, 0 ≤ lam j) (v : Fin (m + 1) → ℝ) (hv0 : v 0 = ∑ j, lam j)
    (hv : ∀ i : Fin m, v i.succ = ∑ j, A i j * lam j) (hne : v ≠ 0) : 0 < v 0 := by
  rcases (Finset.sum_nonneg (fun j _ => hl j) : (0:ℝ) ≤ ∑ j, lam j).lt_or_eq with h | h
  · rw [hv0]; exact h
  · exfalso; apply hne
    have hz : ∀ j, lam j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hl j)).mp h.symm j (Finset.mem_univ _)
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hv0, ← h]; rfl
    · rw [hv i]; simp [hz]
