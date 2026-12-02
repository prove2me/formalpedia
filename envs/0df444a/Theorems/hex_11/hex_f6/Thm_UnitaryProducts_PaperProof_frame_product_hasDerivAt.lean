-- Prove2me | Theorems.hex_11.hex_f6.Thm_UnitaryProducts_PaperProof_frame_product_hasDerivAt
-- name    : UnitaryProducts.PaperProof.frame_product_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:08.747757+00:00
-- url     : https://prove2.me/theorems/11f67ccf-152a-555a-8060-9ee437add0b4
-- title:
--   Paper Proof: frame product has Deriv At
-- statement:
--   the rotating-frame estimate: the product rule for the rotating path and its primitive.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L102-L107
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L102-L107

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frame_product_hasDerivAt {Q S : ℝ → 𝕄} {B : 𝕄} {t : ℝ}
    (hQ : HasDerivAt Q (I • (Q t * B)) t) (hS : HasDerivAt S B t) :
    HasDerivAt (fun u ↦ Q u * S u) (Q t * B + I • (Q t * B * S t)) t := by sorry
