-- Prove2me | solution 1 for QuantumParallelRepetition.Strategy.outcomeProbability_normalized
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-08-09T19:51:15.746346+00:00
-- url     : https://prove2.me/submissions/e48730c8-5dfe-479c-9204-db9c4a23b20c

import Definitions.hex_29.hex_66.Def_quantum_parallel_repetition_game
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Theorems.hex_1a.hex_f7.Thm_QuantumParallelRepetition_Strategy_jointMeasurementOperator_complete

open scoped BigOperators ComplexOrder Kronecker MatrixOrder
open Matrix
open QuantumParallelRepetition
variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B}

open QuantumParallelRepetition.Strategy in
theorem solution
    (S : Strategy G) (x : X) (y : Y) :
    (∑ a : A, ∑ b : B, S.outcomeProbability x y a b) = 1 := by
  classical
  calc
    (∑ a : A, ∑ b : B, S.outcomeProbability x y a b) =
        (Matrix.trace
          (S.state.matrix *
            (∑ a : A, ∑ b : B, S.jointMeasurementOperator x y a b))).re := by
            simp [outcomeProbability, Matrix.mul_sum, Matrix.trace_sum]
    _ = (Matrix.trace S.state.matrix).re := by
      rw [S.jointMeasurementOperator_complete x y]
      simp
    _ = 1 := by rw [S.state.trace_one]; rfl
