-- Prove2me | Theorems.hex_3b.hex_f5.Thm_UnitaryProducts_Corrector_frameBound_eq_closedForm
-- name    : UnitaryProducts.Corrector.frameBound_eq_closedForm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:09:07.099622+00:00
-- url     : https://prove2.me/theorems/3bf5973e-af37-5815-b8a9-e5f8aa5323ac
-- title:
--   Corrector: frame Bound eq closed Form
-- statement:
--   Cotangent partial fractions identify the positive series with the paper's formula.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L103-L105
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L103-L105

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

theorem UnitaryProducts.Corrector.frameBound_eq_closedForm {x : ℝ} (hx0 : 0 < x) (hx : x < 2 * π) :
    frameBound x = (1 - (x / 2) * Real.cot (x / 2)) / x ^ 2 := by sorry
