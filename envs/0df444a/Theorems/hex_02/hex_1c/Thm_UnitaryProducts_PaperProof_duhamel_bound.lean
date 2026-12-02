-- Prove2me | Theorems.hex_02.hex_1c.Thm_UnitaryProducts_PaperProof_duhamel_bound
-- name    : UnitaryProducts.PaperProof.duhamel_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:07.824518+00:00
-- url     : https://prove2.me/theorems/021c1b30-fcd1-57a3-9b53-92389a2bb6a5
-- title:
--   Paper Proof: duhamel bound
-- statement:
--   Equation (2.3), `eq:duhamel`: Theorem 2.2 with one piece (`m = 0`) and
--   zero correction, followed by unitary invariance and the norm of the integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmComparison.lean#L120-L128
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmComparison.lean#L120-L128

module
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.duhamel_bound {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    ‖V b - U b‖ ≤ ∫ t in a..b, ‖K t - G t‖ := by sorry
