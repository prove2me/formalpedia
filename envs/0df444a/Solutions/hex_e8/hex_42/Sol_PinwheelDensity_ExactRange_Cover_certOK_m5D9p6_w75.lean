-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w75
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:42.91797+00:00
-- url     : https://prove2.me/submissions/3a3fd16b-c4ef-4be7-b39b-ba2437ad686e

import Definitions.hex_3c.hex_cc.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w75

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W75 = true := by decide +kernel
