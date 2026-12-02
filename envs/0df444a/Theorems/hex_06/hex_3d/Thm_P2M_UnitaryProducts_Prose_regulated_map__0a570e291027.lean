-- Prove2me | Theorems.hex_06.hex_3d.Thm_P2M_UnitaryProducts_Prose_regulated_map__0a570e291027
-- name    : P2M_UnitaryProducts_Prose_regulated_map__0a570e291027
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:24.9487+00:00
-- url     : https://prove2.me/theorems/063d9b8a-114f-51d5-a82d-bce07162e768
-- title:
--   P2 M Unitary Products Prose regulated map  0a570e291027: P2 M Unitary Products Prose regulated map  0a570e291027
-- statement:
--   Section 2, proof of Theorem 2.2: continuous binary operations preserve regulatedness.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L45-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L45-L50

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
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem P2M_UnitaryProducts_Prose_regulated_map__0a570e291027 {H G : ℝ → 𝕄} {a b : ℝ} (hH : Regulated H a b) (hG : Regulated G a b)
    (f : 𝕄 × 𝕄 → 𝕄) (hf : Continuous f) : Regulated (fun t ↦ f (H t, G t)) a b := by sorry

alias «UnitaryProducts».«Prose».«regulated_map₂» := P2M_UnitaryProducts_Prose_regulated_map__0a570e291027
