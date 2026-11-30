-- Prove2me | solution 1 for BookProof.ChapterLorentzRealRepSum.gram_allR
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T21:16:48.79304+00:00
-- url     : https://prove2.me/submissions/10d0dbd3-3bcc-4eca-aae3-d80f3002b0db

-- Generated from ChapterLorentzRealRepSum.lean — solution of BookProof.ChapterLorentzRealRepSum.gram_allR
import Mathlib
import Definitions.hex_02.hex_9d.Def_ChapterLorentzRealRepSum
import Theorems.hex_7c.hex_01.Thm_BookProof_ChapterLorentzRealRepSum_gram_all
import Theorems.hex_29.hex_de.Thm_BookProof_ChapterLorentzRealRep_castR_mul
import Theorems.hex_be.hex_c6.Thm_BookProof_ChapterLorentzRealRep_castR_trace
import Theorems.hex_e7.hex_b4.Thm_BookProof_ChapterLorentzRealRep_castR_transpose
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRepSum



open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega BookProof.ChapterLorentzRealRep
open Module

set_option maxHeartbeats 1000000 in
theorem solution :
    ∀ i j : Fin 14, ((bAllR i)ᵀ * bAllR j).trace = if i = j then (4 : ℝ) else 0 := by

  intro i j
  rw [bAllR, bAllR, ← castR_transpose, ← castR_mul, castR_trace, gram_all]
  split_ifs <;> norm_num
