-- Prove2me | Theorems.hex_25.hex_00.Thm_UnitaryProducts_PaperProof_transfer_same_projectors
-- name    : UnitaryProducts.PaperProof.transfer_same_projectors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:11.562082+00:00
-- url     : https://prove2.me/theorems/2500c2c9-a8c7-5fd1-80ea-31e00d4eb47c
-- title:
--   Paper Proof: transfer same projectors
-- statement:
--   Section 3: with unchanged endpoint projectors and identity phases, leakage
--   bounds transfer in both directions with additive operator-norm error.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropTransfer.lean#L87-L92
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropTransfer.lean#L87-L92

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.transfer_same_projectors {P Q : 𝕄} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (U W : 𝕄) :
    |‖(1 - Q) * W * P‖ - ‖(1 - Q) * U * P‖| ≤ ‖W - U‖ := by sorry
