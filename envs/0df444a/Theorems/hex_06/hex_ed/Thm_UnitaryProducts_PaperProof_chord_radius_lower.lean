-- Prove2me | Theorems.hex_06.hex_ed.Thm_UnitaryProducts_PaperProof_chord_radius_lower
-- name    : UnitaryProducts.PaperProof.chord_radius_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:20.154736+00:00
-- url     : https://prove2.me/theorems/06ed4e8d-2e6b-5f0d-8637-1eaec9c6e251
-- title:
--   Paper Proof: chord radius lower
-- statement:
--   The scalar squared modulus dominates the radius at the maximal phase width.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L182-L193
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L182-L193

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.chord_radius_lower {w φ u : ℝ} (hw : w < 2 * π)
    (hφ : |φ| ≤ w / 2) (hu : u ∈ Icc (0 : ℝ) 1) :
    radius w (2 * u - 1) ≤
      1 - (1 - (2 * u - 1) ^ 2) * Real.sin (φ / 2) ^ 2 := by sorry
