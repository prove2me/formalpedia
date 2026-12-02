-- Prove2me | Theorems.hex_01.hex_35.Thm_UnitaryProducts_Corrector_norm_positiveFrameSeries_sub_le
-- name    : UnitaryProducts.Corrector.norm_positiveFrameSeries_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:16.489725+00:00
-- url     : https://prove2.me/theorems/0135c28a-1e13-58bf-83bc-0ff28468048a
-- title:
--   Corrector: norm positive Frame Series sub le
-- statement:
--   The positive algebra series is Lipschitz on each smaller convergence ball.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L156-L172
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L156-L172

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

theorem UnitaryProducts.Corrector.norm_positiveFrameSeries_sub_le {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (hr : r < 2 * π) :
    ‖positiveFrameSeries a - positiveFrameSeries b‖ ≤ frameLip r * ‖a - b‖ := by sorry
