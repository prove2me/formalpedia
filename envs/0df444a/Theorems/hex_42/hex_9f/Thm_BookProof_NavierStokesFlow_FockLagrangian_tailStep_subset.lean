-- Prove2me | Theorems.hex_42.hex_9f.Thm_BookProof_NavierStokesFlow_FockLagrangian_tailStep_subset
-- name    : BookProof.NavierStokesFlow.FockLagrangian.tailStep_subset
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-18T13:49:58.873616+00:00
-- url     : https://prove2.me/theorems/429f8d51-d010-4a86-b601-129030768945
-- title:
--   `BookProof.NavierStokesFlow.FockLagrangian.tailStep_subset` (k : ℕ) : tailStep k ⊆ tailFockSet
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesFockParcels`.
--
--   `BookProof.NavierStokesFlow.FockLagrangian.tailStep_subset` (k : ℕ) : tailStep k ⊆ tailFockSet
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.FockLagrangian.tailStep_subset`.

-- Generated from ChapterNavierStokesFockParcels.lean — theorem BookProof.NavierStokesFlow.FockLagrangian.tailStep_subset
import Mathlib
import Definitions.hex_b5.hex_ba.Def_ChapterNavierStokesFockParcels
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_dd.hex_a3.Def_ChapterNavierStokesFockLagrangian
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.FockLagrangian


open MeasureTheory



open FullEsa FockContinuum

variable {Ω : Type*} [MeasurableSpace Ω]

theorem BookProof.NavierStokesFlow.FockLagrangian.tailStep_subset (k : ℕ) : tailStep k ⊆ tailFockSet := by sorry
