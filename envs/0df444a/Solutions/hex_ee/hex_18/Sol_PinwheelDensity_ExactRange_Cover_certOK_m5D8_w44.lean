-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:12:59.060263+00:00
-- url     : https://prove2.me/submissions/26dbe984-240a-4d3a-810b-fc81927851a2

import Definitions.hex_da.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m5D8_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W44 = true := by decide +kernel
