-- Prove2me | Theorems.hex_43.hex_9c.Thm_UnitaryProducts_norm_le_sqrt_of_row_col_sum_le
-- name    : UnitaryProducts.norm_le_sqrt_of_row_col_sum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:52.022466+00:00
-- url     : https://prove2.me/theorems/439cb39d-475e-5781-878b-4b0112c2217d
-- title:
--   Unitary Products: norm le sqrt of row col sum le
-- statement:
--   **Schur test**: row sums `≤ r` and column sums `≤ c` give `‖A‖ ≤ √(r c)`. The paper cites it
--   in §3.1 to bound a Hermitian matrix by its largest absolute row sum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L41-L73
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L41-L73

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator NNReal
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_le_sqrt_of_row_col_sum_le {A : 𝕄} {r c : ℝ} (hr : ∀ i, ∑ j, ‖A i j‖ ≤ r)
    (hc : ∀ j, ∑ i, ‖A i j‖ ≤ c) : ‖A‖ ≤ √(r * c) := by sorry
