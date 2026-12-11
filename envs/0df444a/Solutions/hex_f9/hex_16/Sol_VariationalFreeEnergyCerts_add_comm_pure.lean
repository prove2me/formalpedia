-- Prove2me | solution 1 for VariationalFreeEnergyCerts.add_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:36:34.176296+00:00
-- url     : https://prove2.me/submissions/d577a726-0179-45b8-853b-a1b5e6ed323d

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z
import Theorems.hex_07.hex_d4.Thm_VariationalFreeEnergyCerts_succ_add_pure
import Theorems.hex_b5.hex_cb.Thm_VariationalFreeEnergyCerts_zero_add_pure

open VariationalFreeEnergyCerts

theorem solution (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact (zero_add_pure a).symm
  | succ k ih => exact (congrArg Nat.succ ih).trans (succ_add_pure k a).symm
