-- Prove2me | solution 2 for BookProof.ChapterLorentzRealRep.castR_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:10.799043+00:00
-- url     : https://prove2.me/submissions/3cebe00f-73d5-4cb3-b211-dfc49d12d712

-- Generated from ChapterLorentzRealRep.lean — theorem BookProof.ChapterLorentzRealRep.castR_transpose
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Mathlib
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRep


open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega
theorem solution (A : Matrix (Fin 4) (Fin 4) ℤ) : castR (Aᵀ) = (castR A)ᵀ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
