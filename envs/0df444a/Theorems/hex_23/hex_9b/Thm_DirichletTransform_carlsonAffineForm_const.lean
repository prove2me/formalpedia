-- Prove2me | Theorems.hex_23.hex_9b.Thm_DirichletTransform_carlsonAffineForm_const
-- name    : DirichletTransform.carlsonAffineForm_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:51.655871+00:00
-- url     : https://prove2.me/theorems/239b5335-c03e-4532-8c6e-7aa9cdc186fd
-- title:
--   Dirichlet Transform: carlson Affine Form const
-- statement:
--   The affine form of a constant parameter vector is constant on the standard simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L77-L81
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L77-L81

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonAffineForm_const {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) (w : ℂ) :
    carlsonAffineForm (fun _ ↦ w) u = w := by sorry
