-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:32.024137+00:00
-- url     : https://prove2.me/submissions/961bef67-6076-493b-aff4-62eb53f79171

import Definitions.hex_4d.hex_74.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W25 = true := by decide +kernel
