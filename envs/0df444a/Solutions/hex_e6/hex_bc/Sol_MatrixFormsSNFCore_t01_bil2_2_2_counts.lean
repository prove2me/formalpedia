-- Prove2me | solution 1 for MatrixFormsSNFCore.t01_bil2_2_2_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:24:35.431894+00:00
-- url     : https://prove2.me/submissions/782467a0-fd24-464c-9a7e-e3bfa9824119

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem solution : 9 + 6 + 1 = bilOrder 2 2 ∧ bilDeg 2 2 = 9 := by decide
