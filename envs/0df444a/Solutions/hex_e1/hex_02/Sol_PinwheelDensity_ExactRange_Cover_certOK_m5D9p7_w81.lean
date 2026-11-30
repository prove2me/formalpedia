-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w81
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:33.895381+00:00
-- url     : https://prove2.me/submissions/b4756794-1589-465a-9d0d-2de42f954520

import Definitions.hex_91.hex_df.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w81

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W81 = true := by decide +kernel
