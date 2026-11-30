-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRepFull.w2R_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:07:11.653983+00:00
-- url     : https://prove2.me/submissions/0221152b-2be8-4e47-acc2-723a0296d02b

-- Generated from ChapterLorentzRealRepFull.lean — solution of BookProof.ChapterLorentzRealRepFull.w2R_linearIndependent
import Mathlib
import Definitions.hex_aa.hex_e3.Def_ChapterLorentzRealRepFull
import Theorems.hex_10.hex_df.Thm_BookProof_ChapterLorentzRealRepFull_gram_twoR
import Theorems.hex_b5.hex_b7.Thm_BookProof_ChapterLorentzRealRep_linIndep_of_gram
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
open BookProof.ChapterLorentzRealRepFull



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega BookProof.ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepSum
open Module

set_option maxHeartbeats 1000000 in
theorem solution : LinearIndependent ℝ w2R := linIndep_of_gram w2R gram_twoR
