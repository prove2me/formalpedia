-- Prove2me | Theorems.hex_3e.hex_a7.Thm_UnitaryProducts_Prose_regulated_sub
-- name    : UnitaryProducts.Prose.regulated_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:27:14.053048+00:00
-- url     : https://prove2.me/theorems/3ea7959d-7442-5234-868c-b0caf32698c7
-- title:
--   Prose: regulated sub
-- statement:
--   Section 2, proof of Theorem 2.2: differences of regulated matrix families are regulated.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L62-L64
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L62-L64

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

theorem UnitaryProducts.Prose.regulated_sub {H G : ℝ → 𝕄} {a b : ℝ} (hH : Regulated H a b) (hG : Regulated G a b) :
    Regulated (fun t ↦ H t - G t) a b := by sorry
