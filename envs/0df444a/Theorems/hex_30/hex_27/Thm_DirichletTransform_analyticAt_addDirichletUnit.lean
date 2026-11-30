-- Prove2me | Theorems.hex_30.hex_27.Thm_DirichletTransform_analyticAt_addDirichletUnit
-- name    : DirichletTransform.analyticAt_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:09.824156+00:00
-- url     : https://prove2.me/theorems/3027c583-a2e0-4b3d-b9c8-20066fc7a79d
-- title:
--   Dirichlet Transform: analytic At add Dirichlet Unit
-- statement:
--   Parameter shifts are translations, hence entire.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L26-L32
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ContinuedRelations.lean#L26-L32

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
set_option autoImplicit true
@[expose] public section
open Complex Set MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticAt_addDirichletUnit (i : ι) (b : ι → ℂ) :
    AnalyticAt ℂ (fun c => addDirichletUnit c i) b := by sorry
