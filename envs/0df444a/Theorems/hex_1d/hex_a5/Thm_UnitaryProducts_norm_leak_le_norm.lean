-- Prove2me | Theorems.hex_1d.hex_a5.Thm_UnitaryProducts_norm_leak_le_norm
-- name    : UnitaryProducts.norm_leak_le_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:06:46.006885+00:00
-- url     : https://prove2.me/theorems/1da50981-5627-5ad4-888c-d9e4e83b495e
-- title:
--   Unitary Products: norm leak le norm
-- statement:
--   Compressing a matrix between the complement of one projector and another projector does not
--   increase its norm: $\|(1-P_t)UP_0\|\le\|U\|$ (a step of the proof of the unnumbered Davis–Kahan
--   estimate).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Adiabatic.lean#L62-L65
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Adiabatic.lean#L62-L65

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_leak_le_norm {P₀ Pₜ : 𝕄} (hP₀ : IsStarProjection P₀) (hPₜ : IsStarProjection Pₜ)
    (U : 𝕄) : ‖(1 - Pₜ) * U * P₀‖ ≤ ‖U‖ := by sorry
