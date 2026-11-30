-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:20:58.75355+00:00
-- url     : https://prove2.me/submissions/d0efe3c7-cb5d-482d-8ee9-ae1bc335483c

import Definitions.hex_45.hex_8b.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W0 = true := by decide +kernel
