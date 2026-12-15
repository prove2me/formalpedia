-- Prove2me | solution 1 for DensityBasics.isDensityMatrix_conj
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:46:59.731299+00:00
-- url     : https://prove2.me/submissions/1d724fa7-d5d8-4367-a441-f157f19dcb72

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information

open QAlgorithms
open scoped Matrix ComplexOrder


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {U ρ : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (hρ : IsDensityMatrix ρ) : IsDensityMatrix (U * ρ * Uᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, hρ.2]
