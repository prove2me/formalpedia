-- Prove2me | solution 2 for HelmGearSNFCore.t16_helm_d_odd_6n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:46:04.553759+00:00
-- url     : https://prove2.me/submissions/3f0d2766-92b1-4166-ad4f-e6d5aa6f72e6

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution (n : Nat) : 6 * n = 2 * (3 * n) := by omega
