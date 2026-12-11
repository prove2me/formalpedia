-- Prove2me | solution 1 for YMStringTension.k2_coloring_d6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:52:37.827238+00:00
-- url     : https://prove2.me/submissions/2e0d53c5-1536-4c65-b10f-cc548340faea

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution : checkK2Coloring 6 = true := by decide
