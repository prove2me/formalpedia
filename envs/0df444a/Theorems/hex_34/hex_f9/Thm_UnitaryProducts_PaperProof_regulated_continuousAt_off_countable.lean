-- Prove2me | Theorems.hex_34.hex_f9.Thm_UnitaryProducts_PaperProof_regulated_continuousAt_off_countable
-- name    : UnitaryProducts.PaperProof.regulated_continuousAt_off_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:04.763156+00:00
-- url     : https://prove2.me/theorems/34f91109-c61a-5b1f-8d2e-6da2a7646205
-- title:
--   Paper Proof: regulated continuous At off countable
-- statement:
--   Regulated families are continuous away from a countable subset of the interior
--   of any compact interval. This translates the zero-based result.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L47-L62
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L47-L62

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

theorem UnitaryProducts.PaperProof.regulated_continuousAt_off_countable {H : ℝ → 𝕄} {a b : ℝ}
    (hab : a ≤ b) (hH : IsRegulated H a b) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo a b, t ∉ E → ContinuousAt H t := by sorry
