-- Prove2me | solution 1 for YMGlueballRatio.cert_d4_su4_b1e_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:29:12.251655+00:00
-- url     : https://prove2.me/submissions/cd68ca73-d1b4-4274-8845-5248825ef009

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution : ratioCertValid 13926 19584 53743 78336 2744 5626 1214 2100 = true := by decide
