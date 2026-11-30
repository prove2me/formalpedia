-- Prove2me | Theorems.hex_36.hex_b8.Thm_DirichletTransform_dirichletConvergenceRegion_mono
-- name    : DirichletTransform.dirichletConvergenceRegion_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:14.200212+00:00
-- url     : https://prove2.me/theorems/36b858da-e033-47e1-9333-05188cc8f9de
-- title:
--   Dirichlet Transform: dirichlet Convergence Region mono
-- statement:
--   Increasing the available regularity enlarges the corresponding convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L80-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L80-L83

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

theorem DirichletTransform.dirichletConvergenceRegion_mono {N M : ℕ} (hNM : N ≤ M) :
    dirichletConvergenceRegion (ι := ι) N ⊆ dirichletConvergenceRegion M := by sorry
