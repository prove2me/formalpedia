-- Prove2me | solution 1 for Hodge1Core.cone_kn_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:20:24.901524+00:00
-- url     : https://prove2.me/submissions/fb44f7d7-ea34-4c48-875e-299d94133a29

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (n : Nat) (hn : 3 ≤ n) :
    (n * (n - 1) / 2 - n + 1) + (2 * n - 1) = n + n * (n - 1) / 2 := by
  have h2 : 2 * n ≤ n * (n - 1) := by
    calc
      2 * n = n * 2 := Nat.mul_comm 2 n
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  omega
