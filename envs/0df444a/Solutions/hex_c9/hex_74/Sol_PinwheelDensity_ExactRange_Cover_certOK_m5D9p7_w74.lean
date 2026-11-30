-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w74
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:36.033954+00:00
-- url     : https://prove2.me/submissions/fec64a90-a2b2-4457-89a8-34dede256414

import Definitions.hex_4d.hex_66.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w74

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W74 = true := by decide +kernel
