-- Prove2me | Theorems.hex_15.hex_f0.Thm_UnitaryProducts_Gauge_exists_limit
-- name    : UnitaryProducts.Gauge.exists_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:43.095269+00:00
-- url     : https://prove2.me/theorems/15f09af1-d08c-5732-afc1-cd53813d29df
-- title:
--   Gauge: exists limit
-- statement:
--   A convergent scalar gauge makes the controlled matrix family Cauchy in operator norm
--   along the same filter (the Cauchy step in Section 3.2), and completeness gives a limit.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationRegulated.lean#L31-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/VariationRegulated.lean#L31-L50

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Gauge.exists_limit {H : ℝ → 𝕄} {φ : ℝ → ℝ} {a b : ℝ}
    (hg : Gauge H φ a b) {l : Filter ℝ} [NeBot l] {v : ℝ}
    (hs : ∀ᶠ x in l, x ∈ Icc a b) (hv : Tendsto φ l (𝓝 v)) :
    ∃ M, Tendsto H l (𝓝 M) := by sorry
