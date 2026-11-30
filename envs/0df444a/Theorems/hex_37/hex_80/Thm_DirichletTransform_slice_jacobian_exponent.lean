-- Prove2me | Theorems.hex_37.hex_80.Thm_DirichletTransform_slice_jacobian_exponent
-- name    : DirichletTransform.slice_jacobian_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:50.425313+00:00
-- url     : https://prove2.me/theorems/37804355-830f-5b98-855c-b43d870e0658
-- title:
--   Dirichlet Transform: slice jacobian exponent
-- statement:
--   Jacobian identity for the complementary-coordinate exponent in a simplex slice.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L193-L207
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L193-L207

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

theorem DirichletTransform.slice_jacobian_exponent (i : ι) [Nontrivial ι] (b : ι → ℂ) :
    ((Fintype.card ι - 2 : ℕ) : ℂ) + ∑ q : {j : ι // j ≠ i}, (b q - 1) =
      ∑ q : {j : ι // j ≠ i}, b q - 1 := by sorry
