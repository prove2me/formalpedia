-- Prove2me | Theorems.hex_42.hex_37.Thm_BookProof_ChapterFreeFieldBornSignOrientation_det_flipMatrix_eq_neg_one_iff
-- name    : BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_neg_one_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T08:21:45.308242+00:00
-- url     : https://prove2.me/theorems/42373bb9-314b-413d-a7df-f7d46f5aa048
-- title:
--   `BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_neg_one_iff` (b : Fin n → Bool) : Matrix.det (flipMatrix b) = -1 ↔ Odd (flipCount b)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignOrientation`.
--
--   `BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_neg_one_iff` (b : Fin n → Bool) : Matrix.det (flipMatrix b) = -1 ↔ Odd (flipCount b)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_neg_one_iff`.

-- Generated from ChapterFreeFieldBornSignOrientation.lean — theorem BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_neg_one_iff
import Definitions.hex_d0.hex_a1.Def_ChapterFreeFieldBornSignAction
import Definitions.hex_d2.hex_39.Def_ChapterFreeFieldBornSignHom
import Definitions.hex_5b.hex_b3.Def_ChapterFreeFieldBornSignMatrix
import Mathlib
import Definitions.hex_19.hex_3d.Def_ChapterFreeFieldBornSignOrientation
open BookProof.ChapterFreeFieldBornSignOrientation

variable {n : ℕ}


open BookProof.ChapterFreeFieldBornSignAction
open BookProof.ChapterFreeFieldBornSignHom
open BookProof.ChapterFreeFieldBornSignMatrix

theorem BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_neg_one_iff (b : Fin n → Bool) :
    Matrix.det (flipMatrix b) = -1 ↔ Odd (flipCount b) := by sorry
