-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w157
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:49.247864+00:00
-- url     : https://prove2.me/submissions/a30e3fe7-1674-4f5f-b45c-6aae1d972735

import Definitions.hex_06.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w157

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W157 = true := by decide +kernel
