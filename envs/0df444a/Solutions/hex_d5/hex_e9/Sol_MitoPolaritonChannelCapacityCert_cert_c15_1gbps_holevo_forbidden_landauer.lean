-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.cert_c15_1gbps_holevo_forbidden_landauer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:16:17.681914+00:00
-- url     : https://prove2.me/submissions/b462a602-87c8-4f02-82dc-292edce5bd96

import Mathlib.Tactic.NormNum

theorem solution :
    29 * 100 < 2966 /\
    25 * 693148 + 1000000 < 18400000 /\
    17 * 1840 < 32609 := by
  norm_num
