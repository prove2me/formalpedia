-- Prove2me | Theorems.hex_2d.hex_fb.Thm_BookProof_ChapterLorentzRealRep_gram_10R
-- name    : BookProof.ChapterLorentzRealRep.gram_10R
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T13:24:49.1246+00:00
-- url     : https://prove2.me/theorems/2dfbd960-6651-4429-bca8-c3a77771d0e0
-- title:
--   `BookProof.ChapterLorentzRealRep.gram_10R` : ∀ i j : Fin 6, ((b10R i)ᵀ * b10R j).trace = if i = j then (4 : ℝ) else 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterLorentzRealRep`.
--
--   `BookProof.ChapterLorentzRealRep.gram_10R` : ∀ i j : Fin 6, ((b10R i)ᵀ * b10R j).trace = if i = j then (4 : ℝ) else 0
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterLorentzRealRep.gram_10R`.

-- Generated from ChapterLorentzRealRep.lean — theorem BookProof.ChapterLorentzRealRep.gram_10R
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_7c.hex_ed.Def_ChapterPinOmega
import Mathlib
import Definitions.hex_89.hex_76.Def_ChapterLorentzRealRep
open BookProof.ChapterLorentzRealRep


open Matrix


open BookProof.ChapterA3 BookProof.ChapterPinOmega

theorem BookProof.ChapterLorentzRealRep.gram_10R : ∀ i j : Fin 6, ((b10R i)ᵀ * b10R j).trace = if i = j then (4 : ℝ) else 0 := by sorry
