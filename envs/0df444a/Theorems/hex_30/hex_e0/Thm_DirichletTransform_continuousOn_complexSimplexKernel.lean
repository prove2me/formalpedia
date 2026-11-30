-- Prove2me | Theorems.hex_30.hex_e0.Thm_DirichletTransform_continuousOn_complexSimplexKernel
-- name    : DirichletTransform.continuousOn_complexSimplexKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:02:14.240634+00:00
-- url     : https://prove2.me/theorems/30e02e88-779e-5f12-9b29-0f8e64163c3b
-- title:
--   Dirichlet Transform: continuous On complex Simplex Kernel
-- statement:
--   Joint continuity after restricting the second complex variable to real simplex coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Parametric.lean#L24-L31
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Parametric.lean#L24-L31

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
omit [Fintype κ]

theorem DirichletTransform.continuousOn_complexSimplexKernel
    {U : Set (κ → ℂ)} {W : Set ((κ → ℂ) × (ι → ℂ))}
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : ContinuousOn H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) :
    ContinuousOn (fun p : (κ → ℂ) × (ι → ℝ) => H (p.1, fun i => (p.2 i : ℂ)))
      (U ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι) := by sorry
