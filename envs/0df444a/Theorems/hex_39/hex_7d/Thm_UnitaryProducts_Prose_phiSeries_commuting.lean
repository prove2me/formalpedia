-- Prove2me | Theorems.hex_39.hex_7d.Thm_UnitaryProducts_Prose_phiSeries_commuting
-- name    : UnitaryProducts.Prose.phiSeries_commuting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:47.397647+00:00
-- url     : https://prove2.me/theorems/397d9dc7-8a7b-5c72-9e0e-7d871e817663
-- title:
--   Prose: phi Series commuting
-- statement:
--   The averaging operator fixes matrices commuting with its Hamiltonian.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L104-L112
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L104-L112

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

theorem UnitaryProducts.Prose.phiSeries_commuting [NeZero d] {A B : 𝕄} (hc : Commute A B) :
    Corrector.phiSeries (I • adL A) B = B := by sorry
