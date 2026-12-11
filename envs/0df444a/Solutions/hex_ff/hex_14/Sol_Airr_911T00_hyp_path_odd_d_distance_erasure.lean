-- Prove2me | solution 1 for Airr_911T00.hyp_path_odd_d_distance_erasure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:50:25.85084+00:00
-- url     : https://prove2.me/submissions/71d7e1e4-2e5a-4005-afcf-349c744587bf

theorem solution (d j z : Int) (hd : d % 2 = 1) :
    ((d - 2 * j) * z ≠ -2 ∨ (z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1)) ∧
    ((1 + d - 2 * j) * z ≠ -1) := by
  constructor
  · by_cases hz : z = -1 ∨ z = 0 ∨ z = 1
    · left
      rcases hz with rfl | rfl | rfl <;> omega
    · right
      exact ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr (Or.inl h)), fun h => hz (Or.inr (Or.inr h))⟩
  · intro h
    have heven : (1 + d - 2 * j) % 2 = 0 := by omega
    have hmul : ((1 + d - 2 * j) * z) % 2 = 0 := by
      have hm : (1 + d - 2 * j) = 2 * ((1 + d - 2 * j) / 2) := by omega
      rw [hm, Int.mul_assoc]
      omega
    rw [h] at hmul
    omega
