-- Prove2me | solution 1 for MindUploadPreservation.pooled_outcome_sharp_gap
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:59:18.573159+00:00
-- url     : https://prove2.me/submissions/5741ee8c-45c9-4fb9-afc8-5d20c4e9e452

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

theorem solution
    (nA nB a b u v t : ℤ)
    (hnA : 0 < nA) (hnB : 0 < nB)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcA : a + u ≤ nA) (hcB : b + v ≤ nB)
    (ht : 0 ≤ t) (ht' : t ≤ u + v) :
    let lo := max 0 (t - v)
    let hi := min u t
    let gap := fun x y : ℤ => nB * (a + x) - nA * (b + y)
    (∀ x y : ℤ, 0 ≤ x → x ≤ u → 0 ≤ y → y ≤ v → x + y = t →
      gap lo (t - lo) ≤ gap x y ∧ gap x y ≤ gap hi (t - hi)) ∧
    (∃ x y : ℤ, 0 ≤ x ∧ x ≤ u ∧ 0 ≤ y ∧ y ≤ v ∧ x + y = t ∧
      gap x y = gap lo (t - lo)) ∧
    (∃ x y : ℤ, 0 ≤ x ∧ x ≤ u ∧ 0 ≤ y ∧ y ≤ v ∧ x + y = t ∧
      gap x y = gap hi (t - hi)) := by
  intro lo hi gap
  -- gap x (t - x) is increasing in x, and lo ≤ x ≤ hi on the feasible set
  have hlo0 : 0 ≤ lo := le_max_left _ _
  have hlo1 : t - v ≤ lo := le_max_right _ _
  have hlo2 : lo ≤ u := max_le hu (by linarith)
  have hlo3 : lo ≤ t := max_le ht (by linarith)
  have hhi0 : hi ≤ u := min_le_left _ _
  have hhi1 : hi ≤ t := min_le_right _ _
  have hhi2 : 0 ≤ hi := le_min hu ht
  have hhi3 : t - v ≤ hi := le_min (by linarith) (by linarith)
  have mono : ∀ x x' : ℤ, x ≤ x' → gap x (t - x) ≤ gap x' (t - x') := by
    intro x x' h
    simp only [gap]
    nlinarith
  refine ⟨?_, ⟨lo, t - lo, hlo0, hlo2, (by linarith), (by linarith), (by omega), rfl⟩,
    ⟨hi, t - hi, hhi2, hhi0, (by linarith), (by linarith), (by omega), rfl⟩⟩
  intro x y hx0 hxu hy0 hyv hxy
  obtain rfl : y = t - x := by linarith
  exact ⟨mono _ _ (max_le hx0 (by linarith)), mono _ _ (le_min hxu (by linarith))⟩
