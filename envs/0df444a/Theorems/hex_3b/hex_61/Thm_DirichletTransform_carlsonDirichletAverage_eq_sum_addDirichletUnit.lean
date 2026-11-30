-- Prove2me | Theorems.hex_3b.hex_61.Thm_DirichletTransform_carlsonDirichletAverage_eq_sum_addDirichletUnit
-- name    : DirichletTransform.carlsonDirichletAverage_eq_sum_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:11:07.145927+00:00
-- url     : https://prove2.me/theorems/3b616125-18f1-54d7-864e-f9bece859d4e
-- title:
--   Dirichlet Transform: carlson Dirichlet Average eq sum add Dirichlet Unit
-- statement:
--   Carlson's relation 5.6-1(4) in its original normalization: an average is the weighted
--   sum of its positive unit shifts, with weights `b i / ∑ j, b j`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Relations.lean#L42-L61
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Relations.lean#L42-L61

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_ed.hex_e4.Def_Dirichlet_ParameterShift
public import Definitions.hex_f9.hex_5e.Def_Dirichlet_Average_Associated_Relations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonDirichletAverage_eq_sum_addDirichletUnit [Nonempty ι]
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (z : ι → ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn (fun u : ι → ℝ ↦ f (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    carlsonDirichletAverage b z f =
      ∑ i, (b i / ∑ j, b j) * carlsonDirichletAverage (addDirichletUnit b i) z f := by sorry
