-- Prove2me | Theorems.hex_09.hex_64.Thm_UnitaryProducts_PaperProof_cube_odd_integral
-- name    : UnitaryProducts.PaperProof.cube_odd_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:06.19589+00:00
-- url     : https://prove2.me/theorems/09641c52-2127-575b-8619-6264b3442ff3
-- title:
--   Paper Proof: cube odd integral
-- statement:
--   The odd part of the weight `1+v` integrates to zero.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L95-L102
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L95-L102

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

theorem UnitaryProducts.PaperProof.cube_odd_integral (w : ℝ) :
    (∫ v : ℝ in (-1 : ℝ)..1, v / Real.sqrt (radius w v) ^ 3) = 0 := by sorry
