-- Prove2me | solution 1 for SchurMultiplierRicci.generic_threshold_lt_bezout_cap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:07:01.620591+00:00
-- url     : https://prove2.me/submissions/b895f130-c5c4-46e0-b5ab-b8cd722d1ea5

theorem solution :
    ∀ r : Nat, 3 ≤ r → (r + 1) * r / 2 + 1 < 2 ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases h3 : n < 3
    · have hn : n = 2 := by omega
      subst hn
      decide
    · have hn3 : 3 ≤ n := by omega
      have hih := ih hn3
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]
        omega
      have hmul : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by grind
      have htri : (n + 1 + 1) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1) := by
        rw [hmul]
        have hdiv : ((n + 1) * n + 2 * (n + 1)) / 2 = (n + 1) * n / 2 + (n + 1) := by
          rw [Nat.mul_comm 2 (n + 1), Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
        exact hdiv
      have hlin : n + 1 ≤ (n + 1) * n / 2 := by
        have hge : 2 * (n + 1) ≤ (n + 1) * n := by
          rw [Nat.mul_comm 2 (n + 1)]
          exact Nat.mul_le_mul_left (n + 1) (by omega)
        omega
      omega
