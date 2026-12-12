-- Prove2me | solution 2 for CartanKillingDeligneQuantumRicci.bn_asymptotic_linear_growth_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:33:36.166389+00:00
-- url     : https://prove2.me/submissions/06220506-9c7e-4088-a389-a1dee95c07e2

import Theorems.hex_13.hex_af.Thm_CartanKillingDeligneQuantumRicci_sq_nonneg_int

open CartanKillingDeligneQuantumRicci

theorem solution (n : Int) (hn : n ≥ 3) :
    let n2 := n * n
    let n3 := n2 * n
    let n4 := n2 * n2
    let n5 := n4 * n
    let P := 2 * n2 - 2 * n - 1
    let A := 8 * n * (2 * n - 3) * P
    let B := 2 * (2 * n - 3) * (16 * n4 - 30 * n3 + 6 * n2 + 11 * n - 4)
    let C := (n - 1) * (24 * n5 - 96 * n4 + 98 * n3 + 22 * n2 - 67 * n + 20)
    A * ((n - 3) * (n - 3)) - 2 * B * (n - 3) + 4 * C > 0 ∧
    A * ((n - 2) * (n - 2)) - 2 * B * (n - 2) + 4 * C < 0 ∧
    A * (n - 3) < B := by
  dsimp only
  have hm : n - 3 ≥ 0 := by omega
  let m := n - 3
  have hn_eq : n = m + 3 := by omega
  have hm2 : m * m ≥ 0 := sq_nonneg_int m
  have hm3 : m * m * m ≥ 0 := Int.mul_nonneg hm2 hm
  have hm4 : (m * m) * (m * m) ≥ 0 := Int.mul_nonneg hm2 hm2
  have hm5 : (m * m) * (m * m) * m ≥ 0 := Int.mul_nonneg hm4 hm
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 8 * n * (2 * n - 3) * (2 * (n * n) - 2 * n - 1) * ((n - 3) * (n - 3))
        - 2 * (2 * (2 * n - 3) * (16 * ((n * n) * (n * n)) - 30 * (n * n * n) + 6 * (n * n) + 11 * n - 4)) * (n - 3)
        + 4 * ((n - 1) * (24 * (((n * n) * (n * n)) * n) - 96 * ((n * n) * (n * n))
            + 98 * (n * n * n) + 22 * (n * n) - 67 * n + 20))
        = 64 * ((m * m) * (m * m) * m) + 832 * ((m * m) * (m * m))
          + 4240 * (m * m * m) + 10512 * (m * m) + 12552 * m + 5752 := by
      rw [hn_eq]; grind
    omega
  · have h2 : 8 * n * (2 * n - 3) * (2 * (n * n) - 2 * n - 1) * ((n - 2) * (n - 2))
        - 2 * (2 * (2 * n - 3) * (16 * ((n * n) * (n * n)) - 30 * (n * n * n) + 6 * (n * n) + 11 * n - 4)) * (n - 2)
        + 4 * ((n - 1) * (24 * (((n * n) * (n * n)) * n) - 96 * ((n * n) * (n * n))
            + 98 * (n * n * n) + 22 * (n * n) - 67 * n + 20))
        = -(16 * ((m * m) * (m * m)) + 120 * (m * m * m) + 344 * (m * m) + 484 * m + 284) := by
      rw [hn_eq]; grind
    omega
  · have h3 : 2 * (2 * n - 3) * (16 * ((n * n) * (n * n)) - 30 * (n * n * n) + 6 * (n * n) + 11 * n - 4)
        - 8 * n * (2 * n - 3) * (2 * (n * n) - 2 * n - 1) * (n - 3)
        = 32 * ((m * m) * (m * m) * m) + 440 * ((m * m) * (m * m)) + 2332 * (m * m * m)
          + 5948 * (m * m) + 7274 * m + 3414 := by
      rw [hn_eq]; grind
    omega
