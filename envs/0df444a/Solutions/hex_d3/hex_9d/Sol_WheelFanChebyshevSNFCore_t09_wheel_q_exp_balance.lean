-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t09_wheel_q_exp_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:30:02.6564+00:00
-- url     : https://prove2.me/submissions/7aa16523-5da4-44b0-b517-457068136c9c

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution (n : Nat) (hn : n >= 2) :
    (n - 2) + 1 + 1 + 1 = n + 1 := by omega
