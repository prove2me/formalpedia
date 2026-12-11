-- Prove2me | solution 1 for CommutatorMagic.euler_monomial_action
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:34:11.137874+00:00
-- url     : https://prove2.me/submissions/7dbcd1ae-f18c-4609-91db-6d42880ba0b5

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (d q j : Nat) (h : 2 * j ≤ d) :
    (d + 2 * q) + (d - 2 * j) = 2 * (d + q - j) := by
  omega
