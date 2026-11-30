-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regDirichletMonomialTransform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:56:09.077576+00:00
-- url     : https://prove2.me/submissions/8ef0a24e-3ba3-47c3-bf4a-c7540e766009

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (m : ι → ℕ) :
    AnalyticOnNhd ℂ (regDirichletMonomialTransform m) Set.univ := by
  intro b _
  unfold regDirichletMonomialTransform mvPochhammer
  have hp : AnalyticAt ℂ (fun b : ι → ℂ ↦
      ∏ i, (ascPochhammer ℂ (m i)).eval (b i)) b := by
    apply Finset.analyticAt_fun_prod
    intro i _
    exact ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (ascPochhammer ℂ (m i)))
      (b i) (Set.mem_univ _)).comp_of_eq
        ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt b) rfl
  have hs : AnalyticAt ℂ (fun b : ι → ℂ ↦ ∑ i, (b i + m i : ℂ)) b := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt b).add analyticAt_const
  have hGammaInv : AnalyticAt ℂ (fun z : ℂ ↦ (Gamma z)⁻¹)
      (∑ i, (b i + m i : ℂ)) :=
    (analyticOnNhd_univ_iff_differentiable.mpr
      Complex.differentiable_one_div_Gamma) _ (Set.mem_univ _)
  exact hp.mul (hGammaInv.comp_of_eq hs rfl)
end DirichletTransform
