-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRepFull.decomposition_top
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T06:21:11.682979+00:00
-- url     : https://prove2.me/submissions/079f825f-5a42-44a3-a676-518c65033221

-- Generated from ChapterLorentzRealRepFull.lean — solution of BookProof.ChapterLorentzRealRepFull.decomposition_top
import Mathlib
import Definitions.hex_aa.hex_e3.Def_ChapterLorentzRealRepFull
import Theorems.hex_9b.hex_3f.Thm_BookProof_ChapterLorentzRealRepFull_finrank_matrix
import Theorems.hex_69.hex_77.Thm_BookProof_ChapterLorentzRealRepFull_finrank_full
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepFull



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega BookProof.ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepSum
open Module
open BookProof.ChapterLorentzRealRep

set_option maxHeartbeats 1000000 in
theorem solution : WHalf ⊔ W10 ⊔ WPs ⊔ WTwo = ⊤ := by

  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_full, BookProof.ChapterLorentzRealRepFull.finrank_matrix]
