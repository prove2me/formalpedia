-- Prove2me | solution 1 for Airr_84YTFB.thm31_d4_incidence_and_weingarten_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:05:22.738614+00:00
-- url     : https://prove2.me/submissions/9ed4e745-16fd-429b-bd22-179712534b7f

theorem solution :
    (8 + 8 * 14 = 120) ∧
    (∀ N : Nat, 4 * (N * N) + (4 * (N * N) + 4) = 2 * (4 * (N * N) + 2)) ∧
    (∀ k : Nat, 120 ≤ (k + 5) * ((k + 5) * (k + 5) - 1)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro N
    rw [Nat.two_mul, Nat.add_assoc, Nat.add_comm 2 (4 * (N * N) + 2), Nat.add_assoc]
  · intro k
    have hN : 5 ≤ k + 5 := Nat.le_add_left 5 k
    have hsq : 25 ≤ (k + 5) * (k + 5) := Nat.mul_le_mul hN hN
    have hsub : 24 ≤ (k + 5) * (k + 5) - 1 := Nat.sub_le_sub_right hsq 1
    exact Nat.mul_le_mul hN hsub
