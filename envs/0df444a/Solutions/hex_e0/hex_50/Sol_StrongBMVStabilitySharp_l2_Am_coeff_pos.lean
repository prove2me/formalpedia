-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_Am_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:47:33.480986+00:00
-- url     : https://prove2.me/submissions/dcc7dceb-e269-4d9d-be9e-b2ed989f1737

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m k : Int) (hk : k ≥ 0) (hkm : k ≤ m - 3) :
    let s := m - 3 - k
    k * k - 10 * k * m + 9 * k + 10 * (m * m) - 30 * m + 20
      = k * k + 9 * k + 20 + 10 * (s * k) + 30 * s + 10 * (s * s) ∧
    aNum m k ≥ 120 := by
  intro s
  have hm : m = k + 3 + s := by omega
  have heq : k * k - 10 * k * m + 9 * k + 10 * (m * m) - 30 * m + 20
      = k * k + 9 * k + 20 + 10 * (s * k) + 30 * s + 10 * (s * s) := by
    rw [hm]
    have s1 : (k + 3 + s) * (k + 3 + s)
        = k * k + 6 * k + 9 + 2 * (s * k) + 6 * s + s * s := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have c1 : k * s = s * k := Int.mul_comm k s
      omega
    have s2 : 10 * k * (k + 3 + s) = 10 * (k * k) + 30 * k + 10 * (s * k) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_assoc 10 k k, Int.mul_assoc 10 k s, Int.mul_comm k s]
      omega
    rw [s1, s2]; omega
  refine ⟨heq, ?_⟩
  unfold aNum
  rw [heq]
  have hs : s ≥ 0 := by omega
  have hq : k * k + 9 * k + 20 + 10 * (s * k) + 30 * s + 10 * (s * s) ≥ 20 := by
    have p1 := Int.mul_nonneg hk hk
    have p2 := Int.mul_nonneg hs hk
    have p3 := Int.mul_nonneg hs hs
    omega
  have hp1 : (k + 1) * (k + 2) ≥ 2 := by
    have h := Int.mul_le_mul (show (1 : Int) ≤ k + 1 by omega) (show (2 : Int) ≤ k + 2 by omega) (by omega) (by omega)
    omega
  have hp2 : (k + 1) * (k + 2) * (k + 3) ≥ 6 := by
    have h := Int.mul_le_mul hp1 (show (3 : Int) ≤ k + 3 by omega) (by omega) (by omega)
    omega
  have hp3 := Int.mul_le_mul hp2 hq (by omega) (by omega)
  omega
