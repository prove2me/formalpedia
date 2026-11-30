-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:45.421045+00:00
-- url     : https://prove2.me/submissions/1f5dac7e-9d21-40e3-b4c5-ff595c34f091

import Definitions.hex_87.hex_cd.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W12 = true := by decide +kernel
