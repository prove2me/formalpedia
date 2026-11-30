-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:45.171581+00:00
-- url     : https://prove2.me/submissions/6c694e5b-823e-4b01-9544-752529d2ae4d

import Definitions.hex_66.hex_06.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W30 = true := by decide +kernel
