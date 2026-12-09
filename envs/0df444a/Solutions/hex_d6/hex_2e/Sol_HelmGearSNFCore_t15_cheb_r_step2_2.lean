-- Prove2me | solution 2 for HelmGearSNFCore.t15_cheb_r_step2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:45:53.351683+00:00
-- url     : https://prove2.me/submissions/1a498b0d-7b2e-4873-aaf6-c6566dad5c45

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution : chebR 2 = 4 * chebR 1 - chebR 0 := by decide
