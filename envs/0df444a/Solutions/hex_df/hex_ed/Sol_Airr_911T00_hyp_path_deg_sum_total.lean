-- Prove2me | solution 1 for Airr_911T00.hyp_path_deg_sum_total
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:47:04.479459+00:00
-- url     : https://prove2.me/submissions/55a20faf-819a-41cf-a264-cd9bacf71f2b

theorem solution (d n : Nat) (hn : 2 ≤ n) :
    (2 * (d + 1) + (n - 2) * (d + 2) = n * d + 2 * n - 2) ∧
    (2 * d + (n - 2) * (2 * d) = 2 * n * d - 2 * d) ∧
    (2 * (2 * d + 1) + (n - 2) * (3 * d + 2) = 3 * n * d + 2 * n - 2 * d - 2) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  subst hm
  have hsub : 2 + m - 2 = m := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hsub, Nat.mul_add m d 2, Nat.add_mul 2 m d]
    omega
  · rw [hsub, Nat.mul_assoc 2 (2 + m) d, Nat.add_mul 2 m d, Nat.mul_add 2 (2 * d) (m * d)]
    have hmul : m * (2 * d) = 2 * (m * d) := Nat.mul_left_comm m 2 d
    omega
  · rw [hsub, Nat.mul_add m (3 * d) 2, Nat.mul_assoc 3 (2 + m) d, Nat.add_mul 2 m d, Nat.mul_add 3 (2 * d) (m * d)]
    have hmul : m * (3 * d) = 3 * (m * d) := Nat.mul_left_comm m 3 d
    rw [Nat.mul_add 2 2 m]
    omega
