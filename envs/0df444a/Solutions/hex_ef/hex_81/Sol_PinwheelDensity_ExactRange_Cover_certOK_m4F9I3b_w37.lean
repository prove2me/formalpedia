-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:29.59394+00:00
-- url     : https://prove2.me/submissions/4ba40212-e18e-4075-a995-621bae766f99

import Definitions.hex_a2.hex_17.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW37 = true := by decide +kernel
