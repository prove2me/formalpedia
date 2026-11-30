-- Prove2me | Theorems.hex_2f.hex_6f.Thm_BookProof_SmBrstGhost_occupation_occ
-- name    : BookProof.SmBrstGhost.occupation_occ
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:08:26.921134+00:00
-- url     : https://prove2.me/theorems/2f6f20f4-f011-4147-878c-f7723a9e5864
-- title:
--   `BookProof.SmBrstGhost.occupation_occ` {N : ℕ} (i : Fin N) (S : Finset (Fin N)) : creat i (annih i (occ S)) = if i ∈ S then occ S else 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmBrstGhost`.
--
--   `BookProof.SmBrstGhost.occupation_occ` {N : ℕ} (i : Fin N) (S : Finset (Fin N)) : creat i (annih i (occ S)) = if i ∈ S then occ S else 0
--
--   Formalization note: Lean 4 identifier `BookProof.SmBrstGhost.occupation_occ`.

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.occupation_occ
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_9e.hex_15.Def_ChapterYangMillsSU3
import Mathlib
import Definitions.hex_a0.hex_bb.Def_ChapterSmBrstGhost
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.NavierStokesFlow.FockOfFock
open BookProof.SmCar
open BookProof.SmBrstGhost



open BookProof.SmCar BookProof.BRSTNilpotent BookProof.YangMillsSU3

noncomputable section

variable {m : ℕ}

theorem BookProof.SmBrstGhost.occupation_occ {N : ℕ} (i : Fin N) (S : Finset (Fin N)) :
    creat i (annih i (occ S)) = if i ∈ S then occ S else 0 := by sorry
