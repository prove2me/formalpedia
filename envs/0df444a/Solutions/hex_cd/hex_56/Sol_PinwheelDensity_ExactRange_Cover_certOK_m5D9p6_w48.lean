-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:17.554296+00:00
-- url     : https://prove2.me/submissions/956f73fe-cfbf-4487-8935-be4304601e82

import Definitions.hex_13.hex_48.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W48 = true := by decide +kernel
