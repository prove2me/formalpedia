-- Prove2me | Theorems.hex_39.hex_b1.Thm_DirichletTransform_carlsonAffineForm_affine
-- name    : DirichletTransform.carlsonAffineForm_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:51.110051+00:00
-- url     : https://prove2.me/theorems/39b1368e-9b72-4c7e-8186-3b302151464e
-- title:
--   Dirichlet Transform: carlson Affine Form affine
-- statement:
--   Affine changes in the variables commute with Carlson's affine form on the standard
--   simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L117-L130
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L117-L130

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

theorem DirichletTransform.carlsonAffineForm_affine {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι)
    (a t : ℂ) (z : ι → ℂ) :
    carlsonAffineForm (fun i ↦ a * z i + t) u = a * carlsonAffineForm z u + t := by sorry
