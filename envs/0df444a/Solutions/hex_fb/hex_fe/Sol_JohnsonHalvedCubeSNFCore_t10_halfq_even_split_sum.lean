-- Prove2me | solution 1 for JohnsonHalvedCubeSNFCore.t10_halfq_even_split_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:28:35.899871+00:00
-- url     : https://prove2.me/submissions/8153df2d-784c-4cec-9225-a1d702f35cd4

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem solution (a b x : Nat) :
    (a + b) - a - b + x = x := by omega
