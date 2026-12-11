-- Prove2me | solution 1 for CommutatorMagic.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:36:31.937115+00:00
-- url     : https://prove2.me/submissions/a91a2041-796f-4eb8-ae94-c7dc978c6d1e

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution {x : Int} (hx : x ≥ 0) (n : Nat) : x ^ n ≥ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hx
