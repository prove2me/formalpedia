-- Prove2me | solution 1 for VariationalFreeEnergyCerts.one_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:37:07.103218+00:00
-- url     : https://prove2.me/submissions/7d4af363-c249-4fff-a356-f5f109783b82

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts

theorem solution (n : Nat) : 1 * n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
