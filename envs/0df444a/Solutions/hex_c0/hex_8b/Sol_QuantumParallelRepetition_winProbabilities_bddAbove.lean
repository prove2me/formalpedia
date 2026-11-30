-- Prove2me | solution 1 for QuantumParallelRepetition.winProbabilities_bddAbove
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-08-09T19:55:26.707429+00:00
-- url     : https://prove2.me/submissions/88de0f73-4966-4220-9e0e-43bc3f6f9d90

import Definitions.hex_29.hex_66.Def_quantum_parallel_repetition_game
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Theorems.hex_ed.hex_98.Thm_QuantumParallelRepetition_Strategy_winProbability_le_one

open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
open QuantumParallelRepetition
variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

open QuantumParallelRepetition in
theorem solution (G : Game X Y A B) :
    BddAbove (Set.range (Strategy.winProbability (G := G))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨S, rfl⟩
  exact S.winProbability_le_one
