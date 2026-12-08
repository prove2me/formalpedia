-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t15_three_pow_mod8_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:18:39.112346+00:00
-- url     : https://prove2.me/submissions/e59f48af-bfe0-4800-97e3-361f083ca3f6

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution (x : Nat) :
    (3 * (3 * x)) % 8 = x % 8 := by omega
