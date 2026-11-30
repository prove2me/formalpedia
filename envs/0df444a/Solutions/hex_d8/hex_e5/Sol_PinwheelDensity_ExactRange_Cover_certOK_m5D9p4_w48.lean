-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.305558+00:00
-- url     : https://prove2.me/submissions/a70b80c7-96bf-4f96-aa75-e19fc702549d

import Definitions.hex_9f.hex_ea.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W48 = true := by decide +kernel
