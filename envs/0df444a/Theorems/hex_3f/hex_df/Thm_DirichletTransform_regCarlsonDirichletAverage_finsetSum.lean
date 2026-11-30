-- Prove2me | Theorems.hex_3f.hex_df.Thm_DirichletTransform_regCarlsonDirichletAverage_finsetSum
-- name    : DirichletTransform.regCarlsonDirichletAverage_finsetSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:22:48.645555+00:00
-- url     : https://prove2.me/theorems/3fdf0f74-5713-5c9f-8bbc-87af682e41af
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average finset Sum
-- statement:
--   A finite sum can be passed through a regularized Carlson average on the native convergence
--   domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L204-L214
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L204-L214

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

theorem DirichletTransform.regCarlsonDirichletAverage_finsetSum {κ : Type*} {s : Finset κ}
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (f : κ → ℂ → ℂ)
    (hf : ∀ k ∈ s, ContinuousOn (fun u : ι → ℝ => f k (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    regCarlsonDirichletAverage b z (fun w => ∑ k ∈ s, f k w) =
      ∑ k ∈ s, regCarlsonDirichletAverage b z (f k) := by sorry
