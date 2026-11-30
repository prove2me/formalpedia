-- Prove2me | Theorems.hex_19.hex_c8.Thm_DirichletTransform_zero_mem_convexHull_range_iff
-- name    : DirichletTransform.zero_mem_convexHull_range_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:39.116258+00:00
-- url     : https://prove2.me/theorems/19c886f5-59bb-5c71-b24a-27b1a6cd6ad3
-- title:
--   Dirichlet Transform: zero mem convex Hull range iff
-- statement:
--   Zero lies in the convex hull precisely when the affine form vanishes at
--   some simplex point.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L171-L174
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L171-L174

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.zero_mem_convexHull_range_iff (z : ι → ℂ) :
    (0 : ℂ) ∈ convexHull ℝ (Set.range z) ↔
      ∃ u : Convexity.StdSimplex ℝ ι, carlsonAffineForm z u.coordinates = 0 := by sorry
