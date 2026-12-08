-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t05_p29_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:39:52.924752+00:00
-- url     : https://prove2.me/submissions/76bc933b-f302-4e25-a865-279617256caf

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : 15 + 13 + 1 = 29 ∧ paleyTq 29 = 5 ∧ paleyPer 29 = 42 := by decide
