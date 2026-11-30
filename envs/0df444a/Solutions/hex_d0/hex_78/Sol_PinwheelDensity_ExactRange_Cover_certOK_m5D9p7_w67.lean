-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w67
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:56.612478+00:00
-- url     : https://prove2.me/submissions/0cd53f9c-aaa5-4128-976b-9c3cfc2a2b7c

import Definitions.hex_db.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w67

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W67 = true := by decide +kernel
