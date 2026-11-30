-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:43.347566+00:00
-- url     : https://prove2.me/submissions/deb06360-0b4c-4c29-8241-ec07cf423922

import Definitions.hex_4d.hex_d6.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W52 = true := by decide +kernel
