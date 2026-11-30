-- Prove2me | Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
-- name    : DirichletTransform.sum_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:34:32.728915+00:00
-- url     : https://prove2.me/theorems/2b49e459-158d-45d2-882e-039ecc9dd5da
-- title:
--   Dirichlet Transform: sum add Dirichlet Unit
-- statement:
--   A unit parameter shift increases the total parameter by one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L20-L28
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L20-L28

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

theorem DirichletTransform.sum_addDirichletUnit (b : ι → ℂ) (i : ι) :
    ∑ j, addDirichletUnit b i j = (∑ j, b j) + 1 := by sorry
