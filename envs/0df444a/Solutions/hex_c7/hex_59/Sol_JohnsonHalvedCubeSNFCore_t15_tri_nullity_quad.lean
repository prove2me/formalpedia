-- Prove2me | solution 1 for JohnsonHalvedCubeSNFCore.t15_tri_nullity_quad
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:29:53.803614+00:00
-- url     : https://prove2.me/submissions/43c50457-b7f7-402f-977d-797a77e3075f

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem solution (n : Nat) (hn : n >= 3) :
    n * (n - 1) = (n - 3) * n + 2 * n := by
  have h1 : n - 3 + 2 = n - 1 := by omega
  calc n * (n - 1) = n * ((n - 3) + 2) := by rw [h1]
    _ = n * (n - 3) + n * 2 := Nat.mul_add n (n - 3) 2
    _ = (n - 3) * n + 2 * n := by rw [Nat.mul_comm n (n - 3), Nat.mul_comm n 2]
