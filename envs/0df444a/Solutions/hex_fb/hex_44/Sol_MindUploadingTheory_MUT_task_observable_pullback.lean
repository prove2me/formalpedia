-- Prove2me | solution 1 for MindUploadingTheory.MUT_task_observable_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T06:08:45.800542+00:00
-- url     : https://prove2.me/submissions/0a21b3de-1fd8-4f15-a045-cf9542645a97

import Definitions.hex_e2.hex_3d.Def_MUT_TaskBroadcasting
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Ring.Finset

open MindUploadingTheory
open scoped BigOperators Matrix

theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (N : WildeQIT.QChannel I I) (M X : Matrix I I ℂ) :
    MUT_expectation M (N.apply X) = MUT_expectation (MUT_pullback N M) X := by
  unfold MUT_expectation MUT_pullback WildeQIT.QChannel.apply
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = Matrix.trace ((M * (N.K k * X)) * (N.K k)ᴴ) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace ((N.K k)ᴴ * (M * (N.K k * X))) := Matrix.trace_mul_comm _ _
    _ = _ := by simp [Matrix.mul_assoc]
