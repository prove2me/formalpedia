-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:35:45.213936+00:00
-- url     : https://prove2.me/submissions/49327349-8a3e-4abd-b922-9d1bccd9666e

import Definitions.hex_85.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W28 = true := by decide +kernel
