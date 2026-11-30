-- Prove2me | solution 1 for ProbabilityTheory.iIndepFun.hasLaw_sum_simplexNormalize_gamma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:16:33.581925+00:00
-- url     : https://prove2.me/submissions/1b21dc00-a8be-4769-a84d-3853c6ac1408

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
public import Theorems.hex_7e.hex_91.Thm_ProbabilityTheory_measurable_simplexNormalize
public import Theorems.hex_d0.hex_b4.Thm_ProbabilityTheory_map_sum_simplexNormalize_pi_gammaMeasure
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
attribute [local fun_prop] Convexity.StdSimplex.continuous_map


attribute [local fun_prop] ProbabilityTheory.measurable_simplexNormalize

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ι → Ω → ℝ} {b : ι → ℝ} {r : ℝ}
namespace ProbabilityTheory
namespace iIndepFun
theorem _root_.solution
    (h : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (gammaMeasure (b i) r) P)
    (hb : b ∈ mvRealBetaDomain) (hr : 0 < r) :
    HasLaw (fun ω => (∑ i, X i ω, simplexNormalize (fun i => X i ω)))
      ((gammaMeasure (∑ i, b i) r).prod (dirichletMeasure b)) P := by
  have hm : MeasurePreserving (fun x : ι → ℝ => (∑ i, x i, simplexNormalize x))
      (Measure.pi (fun i => gammaMeasure (b i) r))
      ((gammaMeasure (∑ i, b i) r).prod (dirichletMeasure b)) :=
    ⟨by fun_prop, map_sum_simplexNormalize_pi_gammaMeasure hb hr⟩
  exact hm.fun_comp_hasLaw (h.hasLaw_pi hX)
end iIndepFun
end ProbabilityTheory
