-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t03_wheel_tree_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:28:32.60247+00:00
-- url     : https://prove2.me/submissions/8f073c4b-5a99-4f02-8706-52f52787f3b6

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution :
    luc 10 - 2 = luc 5 ^ 2 ∧
    luc 12 - 2 = 5 * fib 6 ^ 2 ∧
    luc 14 - 2 = luc 7 ^ 2 ∧
    luc 16 - 2 = 5 * fib 8 ^ 2 := by decide
