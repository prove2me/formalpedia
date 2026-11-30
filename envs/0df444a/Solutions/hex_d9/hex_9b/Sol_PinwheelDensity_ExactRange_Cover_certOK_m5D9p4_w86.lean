-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w86
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:20:37.945369+00:00
-- url     : https://prove2.me/submissions/37c15da7-95c6-4da8-b9eb-86a806bc66a4

import Definitions.hex_ae.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w86

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W86 = true := by decide +kernel
