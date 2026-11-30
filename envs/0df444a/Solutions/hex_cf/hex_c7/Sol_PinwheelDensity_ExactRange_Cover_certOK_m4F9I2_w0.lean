-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:32:14.461191+00:00
-- url     : https://prove2.me/submissions/cffe9cf0-f9e9-4880-94da-da18f953ed6e

import Definitions.hex_09.hex_91.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W0 = true := by decide +kernel
