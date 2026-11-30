-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:34.990234+00:00
-- url     : https://prove2.me/submissions/0e1fe569-b58f-4569-998f-3715d2596372

import Definitions.hex_7c.hex_63.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W14 = true := by decide +kernel
