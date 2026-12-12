-- Prove2me | solution 1 for TreeCoverHarmonicSharp.bgrid_sharp_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:08:03.947083+00:00
-- url     : https://prove2.me/submissions/69d48fdc-80ad-456e-a6e1-270ecd40343d

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (m s : Nat) (hs : 1 ≤ s)
    (hmin : ((s - 1) / 2) * (s / 2) < m) :
    (s - 1) * (s - 1) + 3 ≤ 4 * m := by
  have hmod : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases hmod with hev | hodd
  · generalize hr_eq : s / 2 = r
    have hr1 : 1 ≤ r := by omega
    have hdiv1 : (s - 1) / 2 = r - 1 := by omega
    rw [hdiv1, hr_eq] at hmin
    cases r with
    | zero => omega
    | succ k =>
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1] at hmin
      have hs1 : s - 1 = 2 * k + 1 := by omega
      rw [hs1]
      have hlhs : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        have e1 : 2 * k * (2 * k) = 4 * (k * k) := by
          rw [Nat.mul_assoc 2 k (2 * k), Nat.mul_comm k (2 * k), Nat.mul_assoc 2 k k]
          rw [← Nat.mul_assoc 2 2 (k * k)]
        rw [Nat.mul_one k, Nat.mul_add 4 (k * k) k]
        omega
      omega
  · generalize hr_eq : s / 2 = r
    have hdiv1 : (s - 1) / 2 = r := by omega
    rw [hdiv1, hr_eq] at hmin
    have hs1 : s - 1 = 2 * r := by omega
    rw [hs1]
    have hlhs : (2 * r) * (2 * r) = 4 * (r * r) := by
      rw [Nat.mul_assoc 2 r (2 * r), Nat.mul_comm r (2 * r), Nat.mul_assoc 2 r r]
      rw [← Nat.mul_assoc 2 2 (r * r)]
    omega
