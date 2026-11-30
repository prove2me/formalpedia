-- Prove2me | solution 1 for DirichletTransform.integral_dirichletChartDensity_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:21:23.245731+00:00
-- url     : https://prove2.me/submissions/394a5af6-c5d1-4023-a8ba-58c92432c54d

module
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Theorems.hex_66.hex_fa.Thm_DirichletTransform_dirichletChartDensity_mul_eq_indicator
public import Theorems.hex_f6.hex_03.Thm_DirichletTransform_isClosed_stdSimplexFreeCoords
public import Theorems.hex_ca.hex_e3.Thm_MeasureTheory_integral_stdSimplex_eq_integral_freeCoords


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Topology Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (i : ι) (b : ι → ℂ)
    (f : (ι → ℝ) → ℂ) :
    (∫ x, dirichletChartDensity i b x * f (stdSimplexCoordMap i x)) =
      regDirichletIntegral b f := by
  let : Nonempty ι := ⟨i⟩
  rw [dirichletChartDensity_mul_eq_indicator,
    integral_indicator (isClosed_stdSimplexFreeCoords i).measurableSet,
    regDirichletIntegral, integral_stdSimplex_eq_integral_freeCoords i]
end DirichletTransform
