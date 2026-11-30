-- Prove2me | Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
-- name    : DirichletTransform.continuous_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:21.267348+00:00
-- url     : https://prove2.me/theorems/36ed4deb-5ece-53a4-aaa1-fbe73badfab2
-- title:
--   Dirichlet Transform: continuous carlson Affine Form
-- statement:
--   The affine form associated with `z` is continuous in the simplex variable.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L35-L38
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean#L35-L38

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

theorem DirichletTransform.continuous_carlsonAffineForm (z : ι → ℂ) :
    Continuous (carlsonAffineForm z) := by sorry
