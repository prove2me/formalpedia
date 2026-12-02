-- Prove2me | Theorems.hex_22.hex_80.Thm_UnitaryProducts_inverseLevelTime_variation_eq
-- name    : UnitaryProducts.inverseLevelTime_variation_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:22.482454+00:00
-- url     : https://prove2.me/theorems/22805c9c-70f1-5ecc-a6e3-08500c33d5e0
-- title:
--   Unitary Products: inverse Level Time variation eq
-- statement:
--   The inverse-level checkpoints of the variation written out: for `0 < j < n`, `t_j` is the
--   infimum of the times at which the variation has reached `j V_0^T(H) / n`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationMain.lean#L37-L41
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationMain.lean#L37-L41

module
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology NNReal ENNReal
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.inverseLevelTime_variation_eq (H : ℝ → 𝕄) (T : ℝ) {n j : ℕ} (hj0 : j ≠ 0)
    (hjn : j < n) :
    inverseLevelTime (variationGauge H 0) T n j =
      sInf {x ∈ Icc 0 T | (j : ℝ) * variationGauge H 0 T / n ≤ variationGauge H 0 x} := by sorry
