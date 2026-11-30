-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.03783+00:00
-- url     : https://prove2.me/submissions/992d51b5-d0ca-4df2-a23e-853f30dfaa0a

import Definitions.hex_9f.hex_31.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W0 = true := by decide +kernel
