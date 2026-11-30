-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:13.296402+00:00
-- url     : https://prove2.me/submissions/deb8bf2f-750f-4d34-aaca-a69d992e5e9a

import Definitions.hex_ec.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W25 = true := by decide +kernel
