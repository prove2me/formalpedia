-- Prove2me | solution 1 for HelmGearSNFCore.t15_cheb_r_step2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:45:41.296798+00:00
-- url     : https://prove2.me/submissions/79fa53f9-20aa-49f2-b65b-ca7612c245c7

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution : chebR 2 = 4 * chebR 1 - chebR 0 := by decide
