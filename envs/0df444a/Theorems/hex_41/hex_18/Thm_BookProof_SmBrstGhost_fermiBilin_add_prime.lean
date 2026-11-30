-- Prove2me | Theorems.hex_41.hex_18.Thm_BookProof_SmBrstGhost_fermiBilin_add_prime
-- name    : BookProof.SmBrstGhost.fermiBilin_add_prime
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:10:10.479974+00:00
-- url     : https://prove2.me/theorems/41186d92-4d27-4e80-890c-ae5e5d3b9462
-- title:
--   BookProof.SmBrstGhost.fermiBilin_add'
-- statement:
--   BookProof.SmBrstGhost.fermiBilin_add'

-- Generated from ChapterSmBrstGhost.lean — theorem BookProof.SmBrstGhost.fermiBilin_add'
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
variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}
variable {N : ℕ}

theorem BookProof.SmBrstGhost.fermiBilin_add_prime (M P : Matrix (Fin N) (Fin N) ℂ) :
    (fermiBilin (M + P) : Module.End ℂ (FermiFock N)) = fermiBilin M + fermiBilin P := by sorry
