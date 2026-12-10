-- Prove2me | solution 2 for RechtReHigherDegrees.detT_minus_one_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:30:59.265633+00:00
-- url     : https://prove2.me/submissions/697ec953-38e1-4fd2-9e9a-ca98e638224c

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (n lam : Int) :
    detTNum n lam - detTDen n = (3 - lam) * n - 2 := by
  unfold detTNum detTDen
  have h1 : (n - 1) * (n + 2 - 2 * lam) - (n - 1) * (n - 2) = (n - 1) * (4 - 2 * lam) := by
    rw [← Int.mul_sub]; congr 1; omega
  have h2 : (n - 1) * (4 - 2 * lam) + (n - 2) * (lam - 1) = (3 - lam) * n - 2 := by
    have a : (n - 1) * (4 - 2 * lam) = 4 * n - 2 * (n * lam) - 4 + 2 * lam := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      have c1 : n * 4 = 4 * n := Int.mul_comm n 4
      have c2 : n * (2 * lam) = 2 * (n * lam) := Int.mul_left_comm n 2 lam
      omega
    have b : (n - 2) * (lam - 1) = n * lam - n - 2 * lam + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
      omega
    have c : (3 - lam) * n - 2 = 3 * n - n * lam - 2 := by
      rw [Int.sub_mul, Int.mul_comm lam n]
    omega
  omega
