-- Prove2me | Theorems.hex_0c.hex_cc.Thm_BookProof_SmCar_car_creat_creat
-- name    : BookProof.SmCar.car_creat_creat
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T13:27:18.101223+00:00
-- url     : https://prove2.me/theorems/0ccc31e8-7d50-4aa0-a96d-c6f5892612f3
-- title:
--   `BookProof.SmCar.car_creat_creat` (i j : Fin n) : creat i ∘ₗ creat j + creat j ∘ₗ creat i = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSmCarAlgebra`.
--
--   `BookProof.SmCar.car_creat_creat` (i j : Fin n) : creat i ∘ₗ creat j + creat j ∘ₗ creat i = 0
--
--   Formalization note: Lean 4 identifier `BookProof.SmCar.car_creat_creat`.

-- Generated from ChapterSmCarAlgebra.lean — theorem BookProof.SmCar.car_creat_creat
import Mathlib
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
import Definitions.hex_1a.hex_66.Def_ChapterNavierStokesFockSpace
open BookProof.NavierStokesFlow.FockOfFock
open BookProof.SmCar



open Finset

variable {n : ℕ}

theorem BookProof.SmCar.car_creat_creat (i j : Fin n) :
    creat i ∘ₗ creat j + creat j ∘ₗ creat i = 0 := by sorry
