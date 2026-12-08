-- Prove2me | solution 1 for GraphProductCore.corona_iter2_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:16:28.024481+00:00
-- url     : https://prove2.me/submissions/39d25727-49e2-4b71-abe6-42c58b4a0527

theorem solution (n m : Nat) :
    n * (m + 1) + n * (m + 1) * m = n * (m + 1) * (m + 1) := by
  calc
    n * (m + 1) + n * (m + 1) * m
        = n * (m + 1) * 1 + n * (m + 1) * m := by rw [Nat.mul_one]
    _ = n * (m + 1) * (1 + m) := by rw [← Nat.mul_add]
    _ = n * (m + 1) * (m + 1) := by rw [Nat.add_comm 1 m]
