-- Prove2me | solution 1 for YM185.nat_add_ac4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:47:56.410193+00:00
-- url     : https://prove2.me/submissions/7918a79d-5821-430f-bbb9-d59d9992c4ad

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91

open YM185

theorem solution (x y z w : Nat) : (x + y) + (z + w) = (x + z) + (y + w) :=
  Eq.trans (Nat.add_assoc x y (z + w))
    (Eq.trans (congrArg (x + ·) (Nat.add_left_comm y z w))
      (Nat.add_assoc x z (y + w)).symm)
