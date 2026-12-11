-- Prove2me | solution 1 for YMGlueballRatio.cert_d5_su3_b1e_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:27:07.606373+00:00
-- url     : https://prove2.me/submissions/1fdfb82b-2560-437d-8acd-ad5f1ced261e

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution : ratioCertValid 13194 19009 50846 76034 2674 5763 1166 2094 = true := by decide +kernel
