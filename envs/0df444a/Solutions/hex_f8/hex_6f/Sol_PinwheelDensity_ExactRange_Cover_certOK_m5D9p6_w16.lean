-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:21.826228+00:00
-- url     : https://prove2.me/submissions/982f879b-3268-47f5-8fa1-869b3a2b4f82

import Definitions.hex_29.hex_33.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W16 = true := by decide +kernel
