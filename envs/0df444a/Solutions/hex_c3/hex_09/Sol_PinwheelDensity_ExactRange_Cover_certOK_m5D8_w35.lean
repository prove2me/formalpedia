-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:47:51.384384+00:00
-- url     : https://prove2.me/submissions/ae49c8fd-a6e4-4e29-93e5-0b4f0abcc9c5

import Definitions.hex_6c.hex_4d.Def_PinwheelDensity_ExactRange_Cert_m5D8_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W35 = true := by decide +kernel
