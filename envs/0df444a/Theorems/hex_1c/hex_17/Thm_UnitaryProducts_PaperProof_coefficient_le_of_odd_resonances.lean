-- Prove2me | Theorems.hex_1c.hex_17.Thm_UnitaryProducts_PaperProof_coefficient_le_of_odd_resonances
-- name    : UnitaryProducts.PaperProof.coefficient_le_of_odd_resonances
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:33.819774+00:00
-- url     : https://prove2.me/theorems/1c171bc8-6068-56ce-8bdb-d82dc63c1bdb
-- title:
--   Paper Proof: coefficient le of odd resonances
-- statement:
--   A continuous coefficient bounded at all odd-resonant widths below `w`
--   is bounded at `w` itself. This makes the paper's density argument explicit.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L92-L112
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OddResonance.lean#L92-L112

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

theorem UnitaryProducts.PaperProof.coefficient_le_of_odd_resonances {f : ℝ → ℝ} {w c : ℝ}
    (hw : 0 < w) (hf : ContinuousAt f w)
    (hbound : ∀ (ω : ℝ) (T m : ℕ), 0 < ω → ω < w → 0 < T →
      (T : ℝ) * ω = (2 * m + 1) * π → f ω ≤ c) : f w ≤ c := by sorry
