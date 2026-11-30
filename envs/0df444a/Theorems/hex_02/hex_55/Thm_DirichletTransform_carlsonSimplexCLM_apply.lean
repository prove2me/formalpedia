-- Prove2me | Theorems.hex_02.hex_55.Thm_DirichletTransform_carlsonSimplexCLM_apply
-- name    : DirichletTransform.carlsonSimplexCLM_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:30.557123+00:00
-- url     : https://prove2.me/theorems/02559894-c171-5c02-b7e8-2681f72fb1a9
-- title:
--   Dirichlet Transform: carlson Simplex CLM apply
-- statement:
--   Evaluation of the real-linear simplex-coordinate map.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L96-L98
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L96-L98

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

theorem DirichletTransform.carlsonSimplexCLM_apply (z : ι → ℂ) (u : ι → ℝ) :
    carlsonSimplexCLM z u = carlsonAffineForm z u := by sorry
