-- Prove2me | Theorems.hex_30.hex_63.Thm_DirichletTransform_regCarlsonDirichletAverage_tangent
-- name    : DirichletTransform.regCarlsonDirichletAverage_tangent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:24.999498+00:00
-- url     : https://prove2.me/theorems/30635b8a-8eb8-43e8-9b06-ae913ad91e78
-- title:
--   Dirichlet Transform: reg Carlson Dirichlet Average tangent
-- statement:
--   The tangential contiguous relation, on the native convergence domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Deriv.lean#L56-L133
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Deriv.lean#L56-L133

module
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonDirichletAverage_tangent
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (i j : ι) (hij : i ≠ j) :
    (z i - z j) * regCarlsonDirichletAverage (addDirichletUnit (addDirichletUnit b j) i)
      z (deriv f) =
      regCarlsonDirichletAverage (addDirichletUnit b i) z f -
        regCarlsonDirichletAverage (addDirichletUnit b j) z f := by sorry
