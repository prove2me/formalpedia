-- Prove2me | Theorems.hex_0a.hex_62.Thm_DirichletTransform_isRegCarlsonRContinuation_regCarlsonRSlit_of_convexHull
-- name    : DirichletTransform.isRegCarlsonRContinuation_regCarlsonRSlit_of_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:17:35.455539+00:00
-- url     : https://prove2.me/theorems/0a623272-c8ea-5a29-bf57-bb5032780061
-- title:
--   Dirichlet Transform: is Reg Carlson RContinuation reg Carlson RSlit of convex Hull
-- statement:
--   The entire-parameter R-continuation is characterized by its native integral
--   on every convex-hull-admissible slit tuple.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L50-L53
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L50-L53

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isRegCarlsonRContinuation_regCarlsonRSlit_of_convexHull (t : ℂ)
    {z : ι → ℂ} (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    IsRegCarlsonRContinuation t z (fun b => regCarlsonRSlit t b z) := by sorry
