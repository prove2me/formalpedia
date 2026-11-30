-- Prove2me | Theorems.hex_18.hex_e9.Thm_DirichletTransform_convex_carlsonRightHalfPlane
-- name    : DirichletTransform.convex_carlsonRightHalfPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:46:09.909443+00:00
-- url     : https://prove2.me/theorems/18e9657c-00e9-4cae-87b8-296c8d6b3fee
-- title:
--   Dirichlet Transform: convex carlson Right Half Plane
-- statement:
--   The right half-plane is convex over the real scalars.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L187-L188
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Basic.lean#L187-L188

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

theorem DirichletTransform.convex_carlsonRightHalfPlane : Convex ℝ carlsonRightHalfPlane := by sorry
