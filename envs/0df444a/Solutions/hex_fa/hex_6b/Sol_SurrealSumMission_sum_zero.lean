-- Prove2me | solution 1 for SurrealSumMission_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-01T20:33:57.688351+00:00
-- url     : https://prove2.me/submissions/67113d2b-8c9b-486d-8c53-eb7e7e23805b

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem solution (S : SurrealSumMission_SumOp F) :
    S.S (fun _ => 0) = 0 := by
  let z : ℕ → F := fun _ => 0
  have h := S.add z z
  have h' := congrArg (fun x : F => x - S.S z) h
  simpa [z] using h'.symm

