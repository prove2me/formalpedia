-- Prove2me | Theorems.hex_47.hex_9b.Thm_DirichletTransform_addDirichletUnit_mem_mvBetaConvergent
-- name    : DirichletTransform.addDirichletUnit_mem_mvBetaConvergent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:46:28.067498+00:00
-- url     : https://prove2.me/theorems/479b9a74-8fcc-497d-9ac3-184480a7b7b4
-- title:
--   Dirichlet Transform: add Dirichlet Unit mem mv Beta Convergent
-- statement:
--   A positive unit shift preserves the native convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L32-L39
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L32-L39

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_ed.hex_e4.Def_Dirichlet_ParameterShift
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.addDirichletUnit_mem_mvBetaConvergent {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (i : ι) :
    addDirichletUnit b i ∈ mvBetaConvergent := by sorry
