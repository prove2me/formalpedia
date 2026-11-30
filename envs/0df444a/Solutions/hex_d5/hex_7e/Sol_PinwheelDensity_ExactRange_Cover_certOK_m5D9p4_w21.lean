-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:14:36.369483+00:00
-- url     : https://prove2.me/submissions/ee08584d-5714-4f61-a5f9-2967709dfb80

import Definitions.hex_85.hex_8b.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W21 = true := by decide +kernel
