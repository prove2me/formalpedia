-- Prove2me | solution 1 for YMGlueballRatio.cert_d3_su4_b1e_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:26:48.789942+00:00
-- url     : https://prove2.me/submissions/d88b758a-9b43-48a7-b3d6-55721463ecff

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution : ratioCertValid 12365 17282 47428 69125 2744 5591 1140 1966 = true := by decide
