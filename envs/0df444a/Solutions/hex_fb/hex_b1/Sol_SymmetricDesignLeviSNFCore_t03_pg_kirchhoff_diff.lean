-- Prove2me | solution 1 for SymmetricDesignLeviSNFCore.t03_pg_kirchhoff_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:46:36.905711+00:00
-- url     : https://prove2.me/submissions/f95f80ef-6b84-4794-ac33-caf3b8f165fd

import Definitions.hex_18.hex_11.Def_SymmetricDesignLeviSNFCore_8QCAZT

open SymmetricDesignLeviSNFCore

theorem solution (q : Nat) :
    pgDeg q * pgDeg q - q = pgOrder q := by
  unfold pgDeg pgOrder
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega
