-- Prove2me | Theorems.hex_1c.hex_3b.Thm_UnitaryProducts_norm_le_maxRowSum
-- name    : UnitaryProducts.norm_le_maxRowSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:46.427249+00:00
-- url     : https://prove2.me/theorems/1c3b1e45-6b6e-5bdb-8a0d-aca3e059d082
-- title:
--   Unitary Products: norm le max Row Sum
-- statement:
--   A Hermitian matrix is bounded by its largest absolute row sum (§3.1): the Schur test with
--   column sums equal to row sums.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L106-L114
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L106-L114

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

theorem UnitaryProducts.norm_le_maxRowSum {A : 𝕄} (hA : A.IsHermitian) : ‖A‖ ≤ maxRowSum A := by sorry
