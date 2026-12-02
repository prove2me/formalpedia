-- Prove2me | Theorems.hex_14.hex_23.Thm_UnitaryProducts_Paper_circularGap_le_gb
-- name    : UnitaryProducts.Paper.circularGap_le_gb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:34.499123+00:00
-- url     : https://prove2.me/theorems/1423ce61-4365-5e93-a567-fffe0ed13c73
-- title:
--   Paper: circular Gap le gb
-- statement:
--   The circular gap is at most every admissible angular distance between a band phase and a
--   phase of the rest of the spectrum: `circularGap` is the `sInf` of these distances, a set bounded
--   below by `0`. The lower-bound clause of `trackedCircularBand` for $g = \Gamma$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L128-L136
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L128-L136

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.circularGap_le_gb {U : 𝕄} {α β x y : ℝ} (hx : x ∈ Ioo α β) (hy : y ∈ Ioo β (α + 2 * π))
    (hxs : Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ U)
    (hys : Complex.exp (-I * (y : ℂ)) ∈ spectrum ℂ U) :
    circularGap U α β ≤ min (y-x) (2*π-(y-x)) := by sorry
