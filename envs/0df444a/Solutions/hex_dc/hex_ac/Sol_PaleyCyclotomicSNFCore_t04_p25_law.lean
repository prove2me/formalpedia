-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t04_p25_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:39:35.973943+00:00
-- url     : https://prove2.me/submissions/1d30afbf-6981-43c7-9892-ddc61a93e848

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : 12 + 12 + 1 = 25 ∧ paleyTq 25 = 4 ∧ paleyPer 25 = 36 := by decide
