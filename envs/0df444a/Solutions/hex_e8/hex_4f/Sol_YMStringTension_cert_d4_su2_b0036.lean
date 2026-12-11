-- Prove2me | solution 1 for YMStringTension.cert_d4_su2_b0036
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:55:28.16784+00:00
-- url     : https://prove2.me/submissions/36713170-c76e-4bab-a1d3-8b133246cb0d

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 6 717907 3313 = true := by decide
