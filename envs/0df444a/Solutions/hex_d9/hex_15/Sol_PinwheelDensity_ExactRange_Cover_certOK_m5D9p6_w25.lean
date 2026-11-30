-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:09.773268+00:00
-- url     : https://prove2.me/submissions/4da9b1be-64e8-4134-a10d-784d80a2ec9e

import Definitions.hex_c7.hex_da.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W25 = true := by decide +kernel
