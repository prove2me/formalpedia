-- Prove2me | Theorems.hex_24.hex_a8.Thm_UnitaryProducts_Prose_norm_orthogonal_projector_le
-- name    : UnitaryProducts.Prose.norm_orthogonal_projector_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:09.045162+00:00
-- url     : https://prove2.me/theorems/24a8d85e-3498-577b-b7e7-400d9a30492a
-- title:
--   Prose: norm orthogonal projector le
-- statement:
--   Section 4, every orthogonal projection is contractive in the matrix operator norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/SimulationError.lean#L29-L37
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/SimulationError.lean#L29-L37

module
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Prose

theorem UnitaryProducts.Prose.norm_orthogonal_projector_le {P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P) :
    ‖P‖ ≤ 1 := by sorry
