-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:56.831357+00:00
-- url     : https://prove2.me/submissions/68d6f6cc-5175-4dcb-9c29-82bbba78a9b2

import Definitions.hex_7b.hex_05.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW40 = true := by decide +kernel
