-- Prove2me | Theorems.hex_37.hex_2b.Thm_UnitaryProducts_PaperProof_frameBound_sub_zero_nonneg
-- name    : UnitaryProducts.PaperProof.frameBound_sub_zero_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:20.846985+00:00
-- url     : https://prove2.me/theorems/372b84dc-c385-59d7-822e-e78964e49f27
-- title:
--   Paper Proof: frame Bound sub zero nonneg
-- statement:
--   The positive-degree coefficients make `N(w)-N(0)` nonnegative.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L302-L305
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L302-L305

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frameBound_sub_zero_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    0 ≤ frameBound w - frameBound 0 := by sorry
