-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w151
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:23:00.338379+00:00
-- url     : https://prove2.me/submissions/c949cc68-37d4-4bb0-a601-2399a12ede0e

import Definitions.hex_8e.hex_03.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w151

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W151 = true := by decide +kernel
