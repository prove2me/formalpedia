-- Prove2me | solution 2 for YMStringTension.cert_d4_su6_b006
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:57:09.091375+00:00
-- url     : https://prove2.me/submissions/5a890b3e-ae11-4622-8887-d1ea6d30dacc

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : certValid 4 1 100 290367 12365 = true := by decide
