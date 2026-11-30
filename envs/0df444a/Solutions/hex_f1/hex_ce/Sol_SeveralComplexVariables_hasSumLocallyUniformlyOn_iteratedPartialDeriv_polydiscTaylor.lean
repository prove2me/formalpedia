-- Prove2me | solution 1 for SeveralComplexVariables.hasSumLocallyUniformlyOn_iteratedPartialDeriv_polydiscTaylor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:42:12.240528+00:00
-- url     : https://prove2.me/submissions/104883ee-1fd4-47a5-a3e9-1540dc5bca69

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
public import Theorems.hex_63.hex_90.Thm_SeveralComplexVariables_hasSumLocallyUniformlyOn_polydiscTaylor
public import Theorems.hex_1a.hex_b5.Thm_HasSumLocallyUniformlyOn_iteratedPartialDeriv
public import Theorems.hex_8f.hex_02.Thm_SeveralComplexVariables_isOpen_polydiscWithRadii


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution
    {f : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R : Fin d → ℝ} {M : ℝ}
    (hR : ∀ i, 0 < R i) (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) (is : List (Fin d)) :
    HasSumLocallyUniformlyOn
      (fun m : Fin d → ℕ => iteratedPartialDeriv is
        (fun h => (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m))
      (iteratedPartialDeriv is (fun h => f (c + h))) (polydiscWithRadii 0 R) := by
  apply (hasSumLocallyUniformlyOn_polydiscTaylor hR hfc hfa hM).iteratedPartialDeriv
    _ (isOpen_polydiscWithRadii 0 R) is
  intro m z hz
  apply AnalyticAt.smul
  · exact Finset.analyticAt_fun_prod Finset.univ (fun i _ =>
      ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt z).pow (m i))
  · exact analyticAt_const
end SeveralComplexVariables
