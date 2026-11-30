-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:56:38.778307+00:00
-- url     : https://prove2.me/submissions/b1938f97-723f-4832-a111-d39276784155

import Definitions.hex_80.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W5 = true := by decide +kernel
