-- Prove2me | solution 1 for YM185.nat_double
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:48:12.963093+00:00
-- url     : https://prove2.me/submissions/2edf018b-bca0-4630-8ffb-dc0a451fcd1b

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91
import Theorems.hex_b4.hex_75.Thm_YM185_nat_add_mul_c

open YM185

theorem solution (u : Nat) : u + u = 2 * u :=
  Eq.trans (congrArg (· + u) (Nat.one_mul u).symm)
    (Eq.trans (congrArg (1 * u + ·) (Nat.one_mul u).symm) (nat_add_mul_c 1 1 u).symm)
