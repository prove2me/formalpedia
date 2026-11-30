-- Prove2me | Theorems.hex_31.hex_3a.Thm_DirichletTransform_update_mem_carlsonRVariableDomain_of_mem_closedBall
-- name    : DirichletTransform.update_mem_carlsonRVariableDomain_of_mem_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:09:00.867759+00:00
-- url     : https://prove2.me/theorems/313add15-e335-425e-aa2f-4e23e9c2f061
-- title:
--   Dirichlet Transform: update mem carlson RVariable Domain of mem closed Ball
-- statement:
--   A sufficiently small closed ball around one coordinate of a point in the Carlson
--   right-half-plane domain remains in that domain after updating that coordinate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L60-L78
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean#L60-L78

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.update_mem_carlsonRVariableDomain_of_mem_closedBall
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i : ι)
    {w : ℂ} (hw : w ∈ Metric.closedBall (z i) ((z i).re / 2)) :
    Function.update z i w ∈ carlsonRVariableDomain := by sorry
