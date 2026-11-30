-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:11.806037+00:00
-- url     : https://prove2.me/submissions/ca55c8a8-07bc-4743-aab5-08fc91f34377

import Definitions.hex_5e.hex_81.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W2 = true := by decide +kernel
