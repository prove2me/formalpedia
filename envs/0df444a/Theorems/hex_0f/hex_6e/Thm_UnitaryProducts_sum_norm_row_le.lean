-- Prove2me | Theorems.hex_0f.hex_6e.Thm_UnitaryProducts_sum_norm_row_le
-- name    : UnitaryProducts.sum_norm_row_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:48.008065+00:00
-- url     : https://prove2.me/theorems/0f6ee735-c6da-5940-a290-9fde1fbf0be6
-- title:
--   Unitary Products: sum norm row le
-- statement:
--   An $s$-sparse row with entries at most $c$ has absolute sum at most $sc$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L82-L91
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L82-L91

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

theorem UnitaryProducts.sum_norm_row_le {A : 𝕄} {s : ℕ} {c : ℝ} (hs : RowSparse s A) (hc : ∀ i j, ‖A i j‖ ≤ c)
    (i : Fin d) : ∑ j, ‖A i j‖ ≤ s * c := by sorry
