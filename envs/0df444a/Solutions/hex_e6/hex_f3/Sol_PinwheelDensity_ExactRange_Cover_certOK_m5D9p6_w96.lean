-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w96
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:43.067213+00:00
-- url     : https://prove2.me/submissions/674ad873-1d32-4324-b907-5d0a1f2e1edf

import Definitions.hex_49.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w96

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W96 = true := by decide +kernel
