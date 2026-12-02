-- Prove2me | Theorems.hex_12.hex_25.Thm_UnitaryProducts_PaperProof_walk_band_gap_eq
-- name    : UnitaryProducts.PaperProof.walk_band_gap_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:52.416474+00:00
-- url     : https://prove2.me/theorems/1225e50c-d600-5320-beaf-be9ef15d0788
-- title:
--   Paper Proof: walk band gap eq
-- statement:
--   The gap of a walk band is the literal gap of Definition 2.5 at every parameter.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L94-L99
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/WalkBandGap.lean#L94-L99

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.walk_band_gap_eq (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hband : circularBand W α β) (hu : (walk W 1).1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    spectralWindowGap true (W s) (α s) (β s) = circularGap (W s) (α s) (β s) := by sorry
