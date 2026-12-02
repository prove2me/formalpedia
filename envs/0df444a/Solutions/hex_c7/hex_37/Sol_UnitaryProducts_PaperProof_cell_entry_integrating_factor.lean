-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_entry_integrating_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:30:02.667561+00:00
-- url     : https://prove2.me/submissions/092e2957-2d41-49ff-a3f4-20a730ae4975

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
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (x : ℝ) (a : ℂ) (y : ℝ → ℂ)
    (hy : ∀ t : ℝ, HasDerivAt y ((t : ℂ) * a - I * x * y t) t) (τ : ℝ) :
    Complex.exp (I * τ * x) * y τ = y 0 +
      (∫ s in (0 : ℝ)..τ, (s : ℂ) * Complex.exp (I * s * x)) * a := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (I * s * x) * y s)
      (((t : ℂ) * Complex.exp (I * t * x)) * a) t := by
    refine (((((hasDerivAt_ofReal t).const_mul I).mul_const (x : ℂ)).cexp).mul (hy t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t : ℝ ↦
      ((t : ℂ) * Complex.exp (I * t * x)) * a).intervalIntegrable 0 τ)
  rw [intervalIntegral.integral_mul_const] at hi
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at hi
  linear_combination -hi
end UnitaryProducts.PaperProof
