-- Prove2me | solution 1 for UnitaryProducts.Paper.residual_display_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:35:21.471715+00:00
-- url     : https://prove2.me/submissions/17ec4375-1399-4f92-8a60-1c6e89387ca7

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (K G U V Y Yd : 𝕄) :
    let D := I • (star U * (K - G) * V)
    let E := star U * (Yd + I • (K * Y - Y * G)) * V
    let E' := I • (star U * K * Y * V) + star U * Yd * V - I • (star U * Y * G * V)
    D = D - I • E + I • E ∧
    D - I • E + I • E = D - I • E' + I • E ∧
    D - I • E' + I • E =
      I • (star U * (K - G - Yd - I • (K * Y - Y * G)) * V) + I • E := by
  refine ⟨(sub_add_cancel _ _).symm, ?_, ?_⟩ <;>
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
      mul_smul_comm, smul_mul_assoc, mul_assoc] <;> abel
end UnitaryProducts.Paper
