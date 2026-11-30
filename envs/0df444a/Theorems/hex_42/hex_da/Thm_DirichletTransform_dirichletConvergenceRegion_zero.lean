-- Prove2me | Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
-- name    : DirichletTransform.dirichletConvergenceRegion_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:00.01092+00:00
-- url     : https://prove2.me/theorems/42da901c-ffd3-4674-84d5-c91b4aff62f1
-- title:
--   Dirichlet Transform: dirichlet Convergence Region zero
-- statement:
--   The order-zero convergence region is the ordinary domain of absolute convergence.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L73-L76
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L73-L76

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem DirichletTransform.dirichletConvergenceRegion_zero :
    dirichletConvergenceRegion (ι := ι) 0 = mvBetaConvergent := by sorry
