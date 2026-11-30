-- Prove2me | Theorems.hex_46.hex_ca.Thm_DirichletTransform_analyticOnNhd_carlsonTKernel_carlsonAffineForm
-- name    : DirichletTransform.analyticOnNhd_carlsonTKernel_carlsonAffineForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:30.960754+00:00
-- url     : https://prove2.me/theorems/46ca03b2-cebb-5c8e-bb40-c4ad0cf94f9a
-- title:
--   Dirichlet Transform: analytic On Nhd carlson TKernel carlson Affine Form
-- statement:
--   For a fixed simplex point, the T-kernel is analytic in all variables throughout the
--   intrinsic zero-avoiding domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L79-L94
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L79-L94

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_carlsonTKernel_carlsonAffineForm
    (u : ι → ℝ) (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    AnalyticOnNhd ℂ (fun z : ι → ℂ => carlsonTKernel (carlsonAffineForm z u))
      carlsonTVariableDomain := by sorry
