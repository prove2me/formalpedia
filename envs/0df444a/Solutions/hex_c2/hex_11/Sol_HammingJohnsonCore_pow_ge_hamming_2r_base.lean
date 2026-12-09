-- Prove2me | solution 1 for HammingJohnsonCore.pow_ge_hamming_2r_base
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:29:21.643968+00:00
-- url     : https://prove2.me/submissions/19b204f4-6f75-494f-b97c-f5189b83bf25

theorem solution (q : Nat) (hq : 2 ≤ q) :
    2 * (3 * (q - 1) + 1) ≤ q ^ 3 := by
  have hq3 : q ^ 3 = q * q * q := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
  rw [hq3]
  have h2 : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
  have h3 : 2 * (2 * q) ≤ (q * q) * q := by
    calc
      2 * (2 * q) ≤ 2 * (q * q) := Nat.mul_le_mul_left 2 h2
      _ = (q * q) * 2 := by rw [Nat.mul_comm]
      _ ≤ (q * q) * q := Nat.mul_le_mul_left (q * q) hq
  by_cases hq2 : q = 2
  · subst hq2; decide
  · have hq3ge : 3 ≤ q := by omega
    have ha : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3ge
    have hb : (3 * q) * 3 ≤ (q * q) * q := by
      calc
        (3 * q) * 3 ≤ (q * q) * 3 := Nat.mul_le_mul_right 3 ha
        _ ≤ (q * q) * q := Nat.mul_le_mul_left (q * q) hq3ge
    omega
