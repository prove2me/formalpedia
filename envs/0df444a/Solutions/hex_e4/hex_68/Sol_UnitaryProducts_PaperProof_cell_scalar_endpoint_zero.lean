-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_scalar_endpoint_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:54.421929+00:00
-- url     : https://prove2.me/submissions/ebcfb4c6-b983-4694-a34e-55af860b591e

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_23.hex_d3.Thm_UnitaryProducts_Paper_hasDerivAt_ofReal
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof
theorem _root_.solution {τ : ℝ} (hτ : τ = 1 / 2 ∨ τ = -1 / 2) :
    (∫ s in (0 : ℝ)..τ, (s : ℂ) * Complex.exp (I * s * (0 : ℝ))) = 1 / 8 ∧
    ((frameMult 0 - frameMult (0 / 2) / 2 : ℝ) : ℂ) +
      Complex.exp (I * τ * (0 : ℝ)) * (frameMult 0 : ℂ) = 1 / 8 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)^2 / 2) (t : ℂ) t := by
    refine (((hasDerivAt_ofReal t).pow 2).div_const 2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    norm_num
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ)).intervalIntegrable _ _)]
  rcases hτ with rfl | rfl <;> norm_num [frameMult]
end UnitaryProducts.PaperProof
