-- Prove2me | Theorems.hex_24.hex_e2.Thm_UnitaryProducts_Paper_frameBound_eq_closed
-- name    : UnitaryProducts.Paper.frameBound_eq_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:54.659595+00:00
-- url     : https://prove2.me/theorems/24e2e6fe-15e0-5364-90dd-ff26f5f16c32
-- title:
--   Paper: frame Bound eq closed
-- statement:
--   The closed form (eq:N-def) of $\mathcal N$ on $(0, 2\pi)$:
--   $\mathcal N(x) = (1 - (x/2)\cot(x/2))/x^2$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L115-L117
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L115-L117

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts

theorem UnitaryProducts.Paper.frameBound_eq_closed {x : ℝ} (hx0 : 0 < x) (hx : x < 2 * π) :
    frameBound x = (1-(x/2)*Real.cot (x/2))/x^2 := by sorry
