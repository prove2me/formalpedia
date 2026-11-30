-- Prove2me | Theorems.hex_3a.hex_20.Thm_DirichletTransform_ContDiffNearStdSimplex_slice
-- name    : DirichletTransform.ContDiffNearStdSimplex.slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:13:36.899941+00:00
-- url     : https://prove2.me/theorems/3a200df6-2062-47ef-ba1c-999d7d85864d
-- title:
--   Cont Diff Near Std Simplex: slice
-- statement:
--   Finite differentiability near the simplex is inherited by every slice.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L187-L213
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean#L187-L213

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

theorem DirichletTransform.ContDiffNearStdSimplex.slice {N : ℕ} {f : (ι → ℝ) → ℂ}
    (hf : ContDiffNearStdSimplex N f) (i : ι)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffNearStdSimplex N (stdSimplexSlice i t f) := by sorry
