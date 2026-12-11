-- Prove2me | solution 1 for HigherDimSparseRulers.bernstein3_ge_min
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:43:27.028166+00:00
-- url     : https://prove2.me/submissions/a46dcd55-1e05-4465-8fc4-18ce29cfcd77

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9
import Theorems.hex_36.hex_fd.Thm_HigherDimSparseRulers_bernstein3_partition

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (q p b0 b1 b2 b3 M : Nat) (hp : p ≤ q)
    (h0 : M ≤ b0) (h1 : M ≤ b1) (h2 : M ≤ b2) (h3 : M ≤ b3) :
    q * q * q * M ≤
      (q - p) * (q - p) * (q - p) * b0 +
      3 * p * (q - p) * (q - p) * b1 +
      3 * p * p * (q - p) * b2 +
      p * p * p * b3 := by
  have m0 : (q - p) * (q - p) * (q - p) * M ≤ (q - p) * (q - p) * (q - p) * b0 :=
    Nat.mul_le_mul_left _ h0
  have m1 : 3 * p * (q - p) * (q - p) * M ≤ 3 * p * (q - p) * (q - p) * b1 :=
    Nat.mul_le_mul_left _ h1
  have m2 : 3 * p * p * (q - p) * M ≤ 3 * p * p * (q - p) * b2 :=
    Nat.mul_le_mul_left _ h2
  have m3 : p * p * p * M ≤ p * p * p * b3 :=
    Nat.mul_le_mul_left _ h3
  have hsum :
      ((q - p) * (q - p) * (q - p) + 3 * p * (q - p) * (q - p) +
       3 * p * p * (q - p) + p * p * p) * M ≤
      (q - p) * (q - p) * (q - p) * b0 + 3 * p * (q - p) * (q - p) * b1 +
      3 * p * p * (q - p) * b2 + p * p * p * b3 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  rw [bernstein3_partition q p hp] at hsum
  exact hsum
