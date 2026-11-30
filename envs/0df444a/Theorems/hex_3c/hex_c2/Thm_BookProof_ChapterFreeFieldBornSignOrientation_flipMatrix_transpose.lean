-- Prove2me | Theorems.hex_3c.hex_c2.Thm_BookProof_ChapterFreeFieldBornSignOrientation_flipMatrix_transpose
-- name    : BookProof.ChapterFreeFieldBornSignOrientation.flipMatrix_transpose
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T08:15:18.879234+00:00
-- url     : https://prove2.me/theorems/3cc25840-ff0e-49a3-b472-ca67cb66ff71
-- title:
--   `BookProof.ChapterFreeFieldBornSignOrientation.flipMatrix_transpose` (b : Fin n → Bool) : Matrix.transpose (flipMatrix b) = flipMatrix b
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignOrientation`.
--
--   `BookProof.ChapterFreeFieldBornSignOrientation.flipMatrix_transpose` (b : Fin n → Bool) : Matrix.transpose (flipMatrix b) = flipMatrix b
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignOrientation.flipMatrix_transpose`.

-- Generated from ChapterFreeFieldBornSignOrientation.lean — theorem BookProof.ChapterFreeFieldBornSignOrientation.flipMatrix_transpose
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

theorem BookProof.ChapterFreeFieldBornSignOrientation.flipMatrix_transpose (b : Fin n → Bool) :
    Matrix.transpose (flipMatrix b) = flipMatrix b := by sorry
