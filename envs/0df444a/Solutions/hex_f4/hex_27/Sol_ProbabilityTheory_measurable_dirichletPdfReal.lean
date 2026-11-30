-- Prove2me | solution 1 for ProbabilityTheory.measurable_dirichletPdfReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:23:23.677372+00:00
-- url     : https://prove2.me/submissions/a27f042c-aff6-4870-9233-37b6c5408716

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_75.hex_ec.Thm_ProbabilityTheory_measurableSet_stdSimplexInterior
attribute [local fun_prop] Convexity.StdSimplex.continuous_map



set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution (b : ι → ℝ) :
    Measurable (dirichletPdfReal b) := by
  unfold dirichletPdfReal
  exact measurable_const.mul
    ((by
      fun_prop :
      Measurable (fun u : ι → ℝ => ∏ i, u i ^ (b i - 1))).indicator
        (measurableSet_stdSimplexInterior (ι := ι)))
end ProbabilityTheory
