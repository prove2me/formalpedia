-- Prove2me | solution 2 for QuantumSchrijver.thm_capacity_barrier_all_n_ge_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:47:26.762185+00:00
-- url     : https://prove2.me/submissions/bed04bf5-de48-4e04-8521-f45946375274

theorem solution : ∀ n : Nat, 6 ≤ n →
    (n + 2) * (n + 2) < 2 ^ (n + 1)
  | 6, _ => by decide
  | n + 7, _ => by
      have ih : (n + 8) * (n + 8) < 2 ^ (n + 7) := solution (n + 6) (by omega)
      have hpow : 2 ^ (n + 8) = 2 * 2 ^ (n + 7) := by
        show 2 ^ ((n + 7) + 1) = 2 * 2 ^ (n + 7)
        rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : (n + 9) * (n + 9) = n * n + 18 * n + 81 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      have h2 : (n + 8) * (n + 8) = n * n + 16 * n + 64 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      show (n + 9) * (n + 9) < 2 ^ (n + 8)
      rw [hpow, h1]
      rw [h2] at ih
      omega
