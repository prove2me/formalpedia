-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:15.612606+00:00
-- url     : https://prove2.me/submissions/cb7c52c6-43f5-4b4a-ba37-fca58e63151f

import Definitions.hex_64.hex_72.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W20 = true := by decide +kernel
