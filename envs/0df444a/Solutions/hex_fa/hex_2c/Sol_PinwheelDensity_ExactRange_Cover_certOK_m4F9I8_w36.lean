-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.901481+00:00
-- url     : https://prove2.me/submissions/6950d79b-782d-415f-8f90-8e623aa6094d

import Definitions.hex_9b.hex_b3.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W36 = true := by decide +kernel
