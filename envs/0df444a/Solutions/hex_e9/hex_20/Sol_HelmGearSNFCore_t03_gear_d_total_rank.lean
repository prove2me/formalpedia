-- Prove2me | solution 1 for HelmGearSNFCore.t03_gear_d_total_rank
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:43:05.9452+00:00
-- url     : https://prove2.me/submissions/a082c22c-32d4-49ed-9b35-5f7ef6acc0f2

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution (n : Nat) (hn : n ≥ 3) :
    2 + (n - 2) + 1 + n = 2 * n + 1 := by omega
