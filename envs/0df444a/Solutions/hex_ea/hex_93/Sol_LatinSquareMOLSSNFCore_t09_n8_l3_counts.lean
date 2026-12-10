-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t09_n8_l3_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:12:31.457315+00:00
-- url     : https://prove2.me/submissions/50c2b3b3-bcac-4b23-b80b-84381a8e9e82

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution :
    distUnitExp 8 = 42 ∧ distMidExp 8 = 21 ∧ distTopFactor 8 = 105 ∧
    (18 + 1 + 2 + 22 + 2 + 2 + 16 + 1 : Nat) = 64 ∧
    (16 + 4 + 1 + 21 + 3 + 4 + 14 + 1 : Nat) = 64 := by decide
