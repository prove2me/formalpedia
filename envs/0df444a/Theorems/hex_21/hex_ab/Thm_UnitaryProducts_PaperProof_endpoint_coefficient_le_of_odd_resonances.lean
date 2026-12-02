-- Prove2me | Theorems.hex_21.hex_ab.Thm_UnitaryProducts_PaperProof_endpoint_coefficient_le_of_odd_resonances
-- name    : UnitaryProducts.PaperProof.endpoint_coefficient_le_of_odd_resonances
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:34.811172+00:00
-- url     : https://prove2.me/theorems/21ab70ee-7185-5ff9-89b8-aff92119e8bf
-- title:
--   Paper Proof: endpoint coefficient le of odd resonances
-- statement:
--   The closed endpoint coefficient is continuous at every admissible positive
--   width, and hence its values at odd resonances determine its optimal value.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L116-L129
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L116-L129

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.endpoint_coefficient_le_of_odd_resonances {w c : ℝ}
    (hw : 0 < w) (hw2 : w < 2 * π)
    (hbound : ∀ (ω : ℝ) (T m : ℕ), 0 < ω → ω < w → 0 < T →
      (T : ℝ) * ω = (2 * m + 1) * π →
      1 / (2 * ω * Real.sin (ω / 2)) - 1 / ω ^ 2 ≤ c) :
    1 / (2 * w * Real.sin (w / 2)) - 1 / w ^ 2 ≤ c := by sorry
