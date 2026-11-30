-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:04.133393+00:00
-- url     : https://prove2.me/submissions/aa99b1a1-5a8a-4356-8542-383b8fa0a370

import Definitions.hex_af.hex_34.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W33 = true := by decide +kernel
