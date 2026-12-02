-- Prove2me | Theorems.hex_18.hex_68.Thm_UnitaryProducts_PaperProof_cube_odd
-- name    : UnitaryProducts.PaperProof.cube_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:05.353182+00:00
-- url     : https://prove2.me/theorems/18681f06-aba2-5232-9bd0-5f7a790095e6
-- title:
--   Paper Proof: cube odd
-- statement:
--   The integrand `v r(v)^(-3/2)` in Lemma A.2 is odd.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L89-L92
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L89-L92

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.cube_odd (w : ℝ) :
    Function.Odd (fun v : ℝ ↦ v / Real.sqrt (radius w v) ^ 3) := by sorry
