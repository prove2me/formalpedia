-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:23:08.721316+00:00
-- url     : https://prove2.me/submissions/048d974b-9114-41d3-8dab-3fa20e35238c

import Definitions.hex_9a.hex_43.Def_PinwheelDensity_ExactRange_Cert_m4F9I3_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3W13 = true := by decide +kernel
