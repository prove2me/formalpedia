-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t01_p5_p13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:38:46.60096+00:00
-- url     : https://prove2.me/submissions/ac1f52fb-f93c-4288-94f5-1b1283aa4ead

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : paleyTq 13 = 1 ∧ paleyPer 5 = 6 ∧ paleyPer 13 = 18 := by decide
