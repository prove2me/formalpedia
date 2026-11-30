-- Prove2me | Theorems.hex_2a.hex_d8.Thm_DirichletTransform_ContDiffNearStdSimplex_faceRestriction
-- name    : DirichletTransform.ContDiffNearStdSimplex.faceRestriction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:16.90922+00:00
-- url     : https://prove2.me/theorems/2ad80649-2534-5dab-a7a0-f48dbd782f06
-- title:
--   Cont Diff Near Std Simplex: face Restriction
-- statement:
--   Restricting to a boundary face preserves finite differentiability near the corresponding
--   lower-dimensional standard simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L118-L135
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L118-L135

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.ContDiffNearStdSimplex.faceRestriction {N : ℕ} {f : (ι → ℝ) → ℂ}
    (hf : ContDiffNearStdSimplex N f) (i : ι) :
    ContDiffNearStdSimplex N (stdSimplexFaceRestriction i f) := by sorry
