-- Prove2me | solution 1 for HelmGearSNFCore.t16_helm_d_odd_6n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:46:01.918857+00:00
-- url     : https://prove2.me/submissions/f7acf2dc-1e31-4fe3-9be9-d771f42ccee0

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution (n : Nat) : 6 * n = 2 * (3 * n) := by omega
