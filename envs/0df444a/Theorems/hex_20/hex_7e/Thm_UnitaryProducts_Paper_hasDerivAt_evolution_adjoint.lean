-- Prove2me | Theorems.hex_20.hex_7e.Thm_UnitaryProducts_Paper_hasDerivAt_evolution_adjoint
-- name    : UnitaryProducts.Paper.hasDerivAt_evolution_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:05.700052+00:00
-- url     : https://prove2.me/theorems/207efc73-f5b2-5d26-aae3-fda885ed5b6d
-- title:
--   Paper: has Deriv At evolution adjoint
-- statement:
--   Section 2.1, before (2.2): Hermiticity turns `U' = -i K U` into
--   `(U†)' = i U† K`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L100-L103
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L100-L103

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
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.hasDerivAt_evolution_adjoint {U : ℝ → 𝕄} {K : 𝕄} {t : ℝ}
    (hK : K.IsHermitian) (hU : HasDerivAt U (-I • (K * U t)) t) :
    HasDerivAt (fun s ↦ star (U s)) (I • (star (U t) * K)) t := by sorry
