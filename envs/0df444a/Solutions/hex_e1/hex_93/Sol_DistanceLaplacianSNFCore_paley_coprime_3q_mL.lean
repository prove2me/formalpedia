-- Prove2me | solution 1 for DistanceLaplacianSNFCore.paley_coprime_3q_mL
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:54:36.037393+00:00
-- url     : https://prove2.me/submissions/36ec59d2-5cc9-4564-a27b-e96664cdebfa

theorem solution (t : Nat) : Nat.gcd (3 * (4 * t + 1)) (9 * t + 2) = 1 := by
  have h1 : 3 * (4 * t + 1) = (3 * t + 1) + (9 * t + 2) := by omega
  rw [h1, Nat.gcd_add_self_left]
  have h2 : 9 * t + 2 = (6 * t + 1) + (3 * t + 1) := by omega
  rw [h2, Nat.gcd_add_self_right]
  have h3 : 6 * t + 1 = (3 * t) + (3 * t + 1) := by omega
  rw [h3, Nat.gcd_add_self_right]
  have h4 : 3 * t + 1 = 1 + 3 * t := by omega
  rw [h4, Nat.gcd_add_self_left, Nat.gcd_one_left]
