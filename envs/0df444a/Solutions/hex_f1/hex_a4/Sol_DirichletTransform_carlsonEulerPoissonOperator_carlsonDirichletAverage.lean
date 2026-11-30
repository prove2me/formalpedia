-- Prove2me | solution 1 for DirichletTransform.carlsonEulerPoissonOperator_carlsonDirichletAverage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:35.463389+00:00
-- url     : https://prove2.me/submissions/d615d676-8882-4dc5-9101-d971d496be54

module
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Theorems.hex_d2.hex_ba.Thm_DirichletTransform_carlsonEulerPoissonOperator_regCarlsonDirichletAverage
public import Theorems.hex_4a.hex_3e.Thm_DirichletTransform_carlsonEulerPoissonOperator_const_mul


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (i j : ι) :
    carlsonEulerPoissonOperator i j b z
      (fun w => Gamma (∑ k, b k) * regCarlsonDirichletAverage b w f) = 0 := by
  rw [carlsonEulerPoissonOperator_const_mul,
    carlsonEulerPoissonOperator_regCarlsonDirichletAverage hΩopen hΩconv hf hb hz,
    mul_zero]
end DirichletTransform
