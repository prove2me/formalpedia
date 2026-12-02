-- Prove2me | Theorems.hex_2b.hex_69.Thm_UnitaryProducts_eVariationOn_le_lipschitz
-- name    : UnitaryProducts.eVariationOn_le_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:13:01.003071+00:00
-- url     : https://prove2.me/theorems/2b69a6fa-0c62-504e-ac1c-dce4f76e9828
-- title:
--   Unitary Products: e Variation On le lipschitz
-- statement:
--   An $L$-Lipschitz path has variation at most $L$ times the duration (auxiliary JRS
--   specialization after Example 3.7: a
--   $C^2$ path is Lipschitz, so of finite variation).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationGauge.lean#L61-L73
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationGauge.lean#L61-L73

module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set
open scoped Matrix.Norms.L2Operator NNReal ENNReal
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.eVariationOn_le_lipschitz {H : ℝ → 𝕄} {a b : ℝ} {L : ℝ≥0}
    (hH : LipschitzOnWith L H (Icc a b)) :
    eVariationOn H (Icc a b) ≤ ENNReal.ofReal ((L : ℝ) * (b - a)) := by sorry
