-- Prove2me | solution 1 for BornRigidity.d4_simplex_tail_all_k_ge_11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:35:53.799464+00:00
-- url     : https://prove2.me/submissions/46146851-e3ee-4cb9-96cf-572e9d0c886e

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution (k : Nat) (hk : k >= 11) :
    7345637 * 1125 * (k + 1) * (k + 2) > 36700160 * 32768 := by
  have hk1 : k + 1 >= 12 := by omega
  have hk2 : k + 2 >= 13 := by omega
  have hprod : (k + 1) * (k + 2) >= 12 * 13 := Nat.mul_le_mul hk1 hk2
  have hmul : 7345637 * 1125 * ((k + 1) * (k + 2)) >= 7345637 * 1125 * (12 * 13) :=
    Nat.mul_le_mul_left _ hprod
  have hassoc : 7345637 * 1125 * (k + 1) * (k + 2) = 7345637 * 1125 * ((k + 1) * (k + 2)) := by
    rw [Nat.mul_assoc]
  omega
