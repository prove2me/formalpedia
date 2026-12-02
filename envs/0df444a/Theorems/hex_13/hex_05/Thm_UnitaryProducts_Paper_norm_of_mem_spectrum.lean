-- Prove2me | Theorems.hex_13.hex_05.Thm_UnitaryProducts_Paper_norm_of_mem_spectrum
-- name    : UnitaryProducts.Paper.norm_of_mem_spectrum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:27:05.834165+00:00
-- url     : https://prove2.me/theorems/13056164-bc5d-5c56-ba88-9ae9201f9d49
-- title:
--   Paper: norm of mem spectrum
-- statement:
--   The eigenvalues of a unitary matrix have modulus one.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/BandMultiplicity.lean#L74-L77
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/BandMultiplicity.lean#L74-L77

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.norm_of_mem_spectrum {U : 𝕄} (hU : star U * U = 1) {z : ℂ}
    (hz : z ∈ spectrum ℂ U) : ‖z‖=1 := by sorry
