-- Prove2me | Theorems.hex_1b.hex_1e.Thm_DirichletTransform_carlsonAffineForm_mem_rightHalfPlane
-- name    : DirichletTransform.carlsonAffineForm_mem_rightHalfPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:11.457183+00:00
-- url     : https://prove2.me/theorems/1b1e91fa-4706-5978-9d85-243b7823224d
-- title:
--   Dirichlet Transform: carlson Affine Form mem right Half Plane
-- statement:
--   A convex combination of points in the right half-plane remains there.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L44-L52
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Basic.lean#L44-L52

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonAffineForm_mem_rightHalfPlane {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    carlsonAffineForm z u ∈ carlsonRightHalfPlane := by sorry
