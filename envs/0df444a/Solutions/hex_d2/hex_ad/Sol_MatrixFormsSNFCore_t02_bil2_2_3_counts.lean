-- Prove2me | solution 1 for MatrixFormsSNFCore.t02_bil2_2_3_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:24:51.816969+00:00
-- url     : https://prove2.me/submissions/41425f44-9a35-45ad-9726-4a9e692950c0

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem solution : 42 + 21 + 1 = bilOrder 2 3 ∧ bilDeg 2 3 = 21 := by decide
