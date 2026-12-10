-- Prove2me | solution 1 for YM227.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:19:21.648993+00:00
-- url     : https://prove2.me/submissions/a0a70b7f-ce8c-4d3f-bcef-5c08dc45d93e

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_67.hex_30.Thm_YM227_succ_add_z
import Theorems.hex_9e.hex_5d.Thm_YM227_zero_add_z

open YM227

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add_z a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (solution a b)) (succ_add_z b a).symm
