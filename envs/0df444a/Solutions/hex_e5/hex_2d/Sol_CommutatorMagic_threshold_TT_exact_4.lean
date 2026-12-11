-- Prove2me | solution 1 for CommutatorMagic.threshold_TT_exact_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:39:30.520027+00:00
-- url     : https://prove2.me/submissions/dbe02942-bbbb-4c22-87bd-675d34509b4c

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    15 * (7 : Nat) ^ 3 > (15 : Nat) ^ 3 ∧
    15 * (7 : Nat) ^ 4 < (15 : Nat) ^ 4 := by
  decide
