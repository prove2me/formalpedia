-- Prove2me | solution 2 for YMGlueballRatio.cert_d4_su4_b1e_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:29:08.60767+00:00
-- url     : https://prove2.me/submissions/c565c51c-3005-4964-bbc1-f8770292b9a6

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution : ratioCertValid 9320 14979 35323 59930 2358 6431 912 1964 = true := by decide
