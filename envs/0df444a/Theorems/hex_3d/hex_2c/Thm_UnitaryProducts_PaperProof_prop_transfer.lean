-- Prove2me | Theorems.hex_3d.hex_2c.Thm_UnitaryProducts_PaperProof_prop_transfer
-- name    : UnitaryProducts.PaperProof.prop_transfer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:22.238146+00:00
-- url     : https://prove2.me/theorems/3d2c52ef-5cd3-5c16-b104-31ff6ae297be
-- title:
--   Paper Proof: prop transfer
-- statement:
--   Proposition 2.4 (`prop:transfer`) (Transfer of leakage bounds). The evolution and
--   product are arbitrary matrices; only the endpoint phases are unitary. The proof
--   is the paper's commutation, three-term identity, contraction estimates, and
--   reverse triangle inequality. The hypothesis that Q is an orthogonal projector
--   expresses the paper’s setting; the three-term bound does not need it.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropTransfer.lean#L56-L83
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropTransfer.lean#L56-L83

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

theorem UnitaryProducts.PaperProof.prop_transfer {P Q Pt Qt U W A B : 𝕄}
    (hP : IsStarProjection P) (_hQ : IsStarProjection Q)
    (hPt : IsStarProjection Pt) (hQt : IsStarProjection Qt)
    (hA : A ∈ unitary 𝕄) (hB : B ∈ unitary 𝕄)
    (hAQ : Commute A Qt) (hBP : Commute B Pt) :
    |‖(1 - Qt) * W * Pt‖ - ‖(1 - Q) * U * P‖| ≤
      ‖A * W * B - U‖ + ‖U‖ * (‖Pt - P‖ + ‖Qt - Q‖) := by sorry
