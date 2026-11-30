-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:34.91541+00:00
-- url     : https://prove2.me/submissions/8b2388b9-8407-4048-b3db-298df95f8cb9

import Definitions.hex_78.hex_24.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W12 = true := by decide +kernel
