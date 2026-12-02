-- Prove2me | Theorems.hex_1a.hex_fa.Thm_UnitaryProducts_Paper_angularDistance_isLeast
-- name    : UnitaryProducts.Paper.angularDistance_isLeast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:27:47.048497+00:00
-- url     : https://prove2.me/theorems/1afaf3ac-f579-5eba-9dad-77aea957ec7b
-- title:
--   Paper: angular Distance is Least
-- statement:
--   The minimum $\min_{k\in\mathbb Z}|\theta-\phi+2\pi k|$ exists and equals the circular
--   distance; the witness is the negative quotient in reduction modulo $2\pi$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/CircularBands.lean#L52-L87
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/CircularBands.lean#L52-L87

module
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_15.hex_65.Def_UnitaryProducts_Spectral_SampledWidth
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.angularDistance_isLeast (θ φ : ℝ) :
    IsLeast (Set.range (fun k : ℤ ↦ |θ-φ+2*π*k|)) (angularDistance θ φ) := by sorry
