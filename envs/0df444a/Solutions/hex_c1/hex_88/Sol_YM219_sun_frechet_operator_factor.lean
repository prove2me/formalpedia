-- Prove2me | solution 1 for YM219.sun_frechet_operator_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:48:46.535918+00:00
-- url     : https://prove2.me/submissions/84a36ad3-e9f3-4d34-9b64-de80c0380d57

theorem solution :
    ∀ k : Nat, k + 2 ≤ (k + 2) + k ∧ (k + 2) + k < (k + 2) + (k + 2) := by
  intro k
  constructor
  · exact Nat.le_add_right (k + 2) k
  · exact Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_succ k)) (k + 2)
