-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t11_pal12_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:57:39.263696+00:00
-- url     : https://prove2.me/submissions/384bdff5-1b70-4c3c-a036-cea26aaa6d16

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    (14 + 10 + 2 + 22 : Nat) = hadGraphOrder 12 ∧ (2 + 10 + 10 + 3 + 23 : Nat) = hadGraphOrder 12 := by decide
