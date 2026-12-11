-- Prove2me | solution 1 for CommutatorMagic.rational_householder_one_layer_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:40:20.023246+00:00
-- url     : https://prove2.me/submissions/96c09334-3428-4e68-8ada-e5faa099bbd3

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution :
    15 * (7 : Int) < 135 ∧
    (3 : Int) * (135 + 7) * 225 = 142 * 5 * 135 ∧
    (142 : Int) * 225 * 8 = 71 * 225 * 16 ∧
    (71 : Int) < 9 * 8 := by
  decide
