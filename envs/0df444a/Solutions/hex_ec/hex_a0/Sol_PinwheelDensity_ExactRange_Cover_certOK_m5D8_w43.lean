-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:43:20.287567+00:00
-- url     : https://prove2.me/submissions/8dcf9f75-7653-4c4f-8bc5-229ae0834f51

import Definitions.hex_73.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W43 = true := by decide +kernel
