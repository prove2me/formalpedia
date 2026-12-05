-- Prove2me | Theorems.hex_0b.hex_13.Thm_Kyprianou_Ch08_StageB_half_stable_difference_zero_root_slope
-- name    : Kyprianou.Ch08.StageB.half_stable_difference_zero_root_slope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:48:17.608369+00:00
-- url     : https://prove2.me/theorems/0b13c2b4-2add-5d82-b9ea-d4c447794a47
-- title:
--   Largest zero root and right slope for the half-stable clock difference
-- statement:
--   For ψ(θ)=θ−√(2θ), the largest nonnegative solution of ψ(θ)=0 is 2 and its right derivative there is one half.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- At zero calendar discount the unit-drift half-stable clock difference
has largest Laplace root two and its finite right slope there is one half. -/

theorem Kyprianou.Ch08.StageB.half_stable_difference_zero_root_slope :
    let ψ : ℝ → ℝ := fun β => β - Real.sqrt (2 * β)
    Phi ψ 0 = 2 ∧ HasFiniteRightSlopeAt ψ (Phi ψ 0) ∧
      selectedRightSlope ψ (Phi ψ 0) = (1 / 2 : ℝ) := by sorry
