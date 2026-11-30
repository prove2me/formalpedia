-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:54:00.523504+00:00
-- url     : https://prove2.me/submissions/a288cc81-63c4-4c93-8f70-dc1c225e89ba

import Definitions.hex_11.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W50 = true := by decide +kernel
