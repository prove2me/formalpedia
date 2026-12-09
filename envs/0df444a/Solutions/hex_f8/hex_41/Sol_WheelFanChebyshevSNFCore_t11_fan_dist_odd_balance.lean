-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t11_fan_dist_odd_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:30:31.261531+00:00
-- url     : https://prove2.me/submissions/dd079c4b-578e-41c3-b695-017b8923dbf1

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution (n : Nat) (hn : n >= 1) :
    (n - 1) + 2 = n + 1 := by omega
