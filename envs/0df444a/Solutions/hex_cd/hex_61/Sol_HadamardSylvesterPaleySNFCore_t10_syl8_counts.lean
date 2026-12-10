-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t10_syl8_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:57:27.813547+00:00
-- url     : https://prove2.me/submissions/51a82e23-6b53-453b-8b50-5e98a9b0e29c

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    (10 + 6 + 2 + 14 : Nat) = hadGraphOrder 8 ∧ (2 + 12 + 2 + 1 + 15 : Nat) = hadGraphOrder 8 := by decide
