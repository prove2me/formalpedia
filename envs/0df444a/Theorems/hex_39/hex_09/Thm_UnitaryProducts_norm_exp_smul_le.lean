-- Prove2me | Theorems.hex_39.hex_09.Thm_UnitaryProducts_norm_exp_smul_le
-- name    : UnitaryProducts.norm_exp_smul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:41.340167+00:00
-- url     : https://prove2.me/theorems/39099206-59ad-5566-9507-f9730a73f88c
-- title:
--   Unitary Products: norm exp smul le
-- statement:
--   **Growth of real exponentials** (Grönwall): `‖e^{sX}‖ ≤ e^{s‖X‖}` for `s ≥ 0`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Exponential.lean#L31-L39
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Exponential.lean#L31-L39

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_exp_smul_le (X : 𝕄) {s : ℝ} (hs : 0 ≤ s) : ‖exp (s • X)‖ ≤ Real.exp (s * ‖X‖) := by sorry
