-- Prove2me | solution 1 for ProbabilityTheory.memLp_dirichletMeasure_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:46:10.413373+00:00
-- url     : https://prove2.me/submissions/fcaac6b8-ca3a-4c3c-bc6c-fbe529524d91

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
public import Theorems.hex_de.hex_5c.Thm_ProbabilityTheory_dirichletMeasure_restrict
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_isProbabilityMeasure_dirichletMeasure
public import Theorems.hex_08.hex_01.Thm_MeasureTheory_Measure_memLp_coordinate_of_restrict_stdSimplex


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
theorem _root_.solution
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (i : ι) (p : ℝ≥0∞) :
    MemLp (fun u : ι → ℝ => u i) p (dirichletMeasure b) := by
  let : Nonempty ι := ⟨i⟩
  let : IsProbabilityMeasure (dirichletMeasure b) := isProbabilityMeasure_dirichletMeasure hb
  exact memLp_coordinate_of_restrict_stdSimplex (dirichletMeasure_restrict b) i p
end ProbabilityTheory
