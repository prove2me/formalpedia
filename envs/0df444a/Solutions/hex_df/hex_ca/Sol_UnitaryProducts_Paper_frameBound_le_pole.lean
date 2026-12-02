-- Prove2me | solution 1 for UnitaryProducts.Paper.frameBound_le_pole
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:34:34.37094+00:00
-- url     : https://prove2.me/submissions/734291c1-4370-4ce5-b943-4b3bc53cc771

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Theorems.hex_4c.hex_69.Thm_UnitaryProducts_Paper_frameBound_le_zero_ratio

set_option autoImplicit true
@[expose] public section
public section
open Real Set Complex UnitaryProducts.Corrector UnitaryProducts Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    frameBound w ≤ π/(6*(2*π-w)) := by
  have hθ : 0 < 2*π-w := sub_pos.mpr hw
  have hden : 2*π*(2*π-w) ≤ 4 * π^2-w ^ 2 := by linarith [mul_nonneg hw0 hθ.le]
  calc frameBound w ≤ (π^2/3)/(4 * π^2-w ^ 2) := frameBound_le_zero_ratio hw0 hw
    _ ≤ (π^2/3)/(2*π*(2*π-w)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos two_pi_pos hθ) hden
    _ = π/(6*(2*π-w)) := by
        rw [div_eq_div_iff (mul_pos two_pi_pos hθ).ne' (mul_pos (by norm_num) hθ).ne']; ring
end UnitaryProducts.Paper
