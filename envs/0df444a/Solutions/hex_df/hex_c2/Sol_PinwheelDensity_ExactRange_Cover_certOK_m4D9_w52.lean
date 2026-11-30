-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:03:17.421169+00:00
-- url     : https://prove2.me/submissions/aaff3a12-232d-4d16-92c9-e328d641ef1c

import Definitions.hex_33.hex_85.Def_PinwheelDensity_ExactRange_Cert_m4D9_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W52 = true := by decide +kernel
