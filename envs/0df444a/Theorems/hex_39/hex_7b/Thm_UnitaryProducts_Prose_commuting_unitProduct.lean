-- Prove2me | Theorems.hex_39.hex_7b.Thm_UnitaryProducts_Prose_commuting_unitProduct
-- name    : UnitaryProducts.Prose.commuting_unitProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:42.303105+00:00
-- url     : https://prove2.me/theorems/397b4c67-80b8-5b61-add1-84e21b94c8f3
-- title:
--   Prose: commuting unit Product
-- statement:
--   The unit-step product for commuting values is the left-endpoint sum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L50-L57
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L50-L57

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.commuting_unitProduct {H : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Commute (H s) (H t)) :
    (unitProduct H T).1 = evol (∑ j ∈ Finset.range T, H (j / T)) 1 := by sorry
