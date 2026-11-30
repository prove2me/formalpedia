-- Prove2me | Theorems.hex_41.hex_cb.Thm_BookProof_NavierStokesFlow_FockLagrangian_vacState_mem_core
-- name    : BookProof.NavierStokesFlow.FockLagrangian.vacState_mem_core
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-18T13:51:51.691819+00:00
-- url     : https://prove2.me/theorems/41cb6eb7-34d5-40e4-8f27-0a5ca72a703c
-- title:
--   `BookProof.NavierStokesFlow.FockLagrangian.vacState_mem_core` : vacState ∈ momFock.core
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockParcels`.
--
--   `BookProof.NavierStokesFlow.FockLagrangian.vacState_mem_core` : vacState ∈ momFock.core
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockLagrangian.vacState_mem_core`.

-- Generated from ChapterNavierStokesFockParcels.lean — theorem BookProof.NavierStokesFlow.FockLagrangian.vacState_mem_core
import Mathlib
import Definitions.hex_b5.hex_ba.Def_ChapterNavierStokesFockParcels
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_dd.hex_a3.Def_ChapterNavierStokesFockLagrangian
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockLagrangian


open MeasureTheory



open FullEsa FockContinuum

variable {Ω : Type*} [MeasurableSpace Ω]

theorem BookProof.NavierStokesFlow.FockLagrangian.vacState_mem_core : vacState ∈ momFock.core := by sorry
