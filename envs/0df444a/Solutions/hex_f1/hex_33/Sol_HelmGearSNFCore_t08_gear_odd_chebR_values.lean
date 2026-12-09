-- Prove2me | solution 1 for HelmGearSNFCore.t08_gear_odd_chebR_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:44:13.279021+00:00
-- url     : https://prove2.me/submissions/a5cc2e41-321f-4869-928b-f738432a5017

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution :
    chebR 1 = 5 ∧ chebR 2 = 19 ∧ chebR 3 = 71 ∧ chebR 4 = 265 := by decide
