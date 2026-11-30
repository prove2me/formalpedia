-- Prove2me | Theorems.hex_02.hex_d5.Thm_BookProof_SmBrstGhost_creat_sq
-- name    : BookProof.SmBrstGhost.creat_sq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T12:59:17.89582+00:00
-- url     : https://prove2.me/theorems/02d51689-4012-413d-9a66-86958b0f3807
-- title:
--   `BookProof.SmBrstGhost.creat_sq` {N : ℕ} (i : Fin N) : (creat i : Module.End ℂ (FermiFock N)) * creat i = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.creat_sq` {N : ℕ} (i : Fin N) : (creat i : Module.End ℂ (FermiFock N)) * creat i = 0
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.creat_sq`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.creat_sq
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar
open BookProof.SmBrstGhost



open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}

theorem BookProof.SmBrstGhost.creat_sq {N : ℕ} (i : Fin N) :
    (creat i : Module.End ℂ (FermiFock N)) * creat i = 0 := by sorry
