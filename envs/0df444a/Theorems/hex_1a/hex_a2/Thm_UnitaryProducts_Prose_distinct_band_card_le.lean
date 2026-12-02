-- Prove2me | Theorems.hex_1a.hex_a2.Thm_UnitaryProducts_Prose_distinct_band_card_le
-- name    : UnitaryProducts.Prose.distinct_band_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:00.931942+00:00
-- url     : https://prove2.me/theorems/1aa20e58-da4a-5596-93db-b159e69d0d9c
-- title:
--   Prose: distinct band card le
-- statement:
--   Section 3, the parenthesis after the JRS citation: the number of distinct band
--    eigenvalues is at most the number counted with multiplicity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L165-L167
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L165-L167

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.distinct_band_card_le {A : 𝕄} (hA : A.IsHermitian) (S : Finset (Fin d)) :
    (S.image hA.eigenvalues).card ≤ S.card := by sorry
