-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:45.216261+00:00
-- url     : https://prove2.me/submissions/ca8f8e60-8c38-4979-925c-09f378690300

import Definitions.hex_09.hex_17.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W40 = true := by decide +kernel
