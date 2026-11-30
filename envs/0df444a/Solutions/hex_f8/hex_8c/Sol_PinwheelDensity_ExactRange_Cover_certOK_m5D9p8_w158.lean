-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w158
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:06.004271+00:00
-- url     : https://prove2.me/submissions/6ef5fd50-62fd-4ad0-aaa2-24d746e1bf86

import Definitions.hex_f2.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w158

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W158 = true := by decide +kernel
