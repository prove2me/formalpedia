-- Prove2me | solution 1 for JohnsonHalvedCubeSNFCore.t09_halfq_ranks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:28:24.663267+00:00
-- url     : https://prove2.me/submissions/d840a141-7e8a-4abd-a772-374fa1f12fc2

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem solution :
    4 + 1 + 3 = halfCubeOrder 4 ∧
    5 + 1 + 10 = halfCubeOrder 5 ∧
    6 + 1 + 25 = halfCubeOrder 6 ∧
    7 + 1 + 56 = halfCubeOrder 7 ∧
    8 + 1 + 119 = halfCubeOrder 8 := by decide
