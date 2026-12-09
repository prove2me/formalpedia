-- Prove2me | solution 1 for HelmGearSNFCore.t02_gear_a_total_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:42:49.332+00:00
-- url     : https://prove2.me/submissions/514d4418-c507-4cab-b463-924b1fa403e9

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution (n : Nat) (hn : n ≥ 3) : (2 * n - 2) + 3 = 2 * n + 1 := by omega
