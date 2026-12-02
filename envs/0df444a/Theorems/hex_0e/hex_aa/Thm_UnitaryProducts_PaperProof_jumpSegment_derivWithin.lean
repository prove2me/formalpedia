-- Prove2me | Theorems.hex_0e.hex_aa.Thm_UnitaryProducts_PaperProof_jumpSegment_derivWithin
-- name    : UnitaryProducts.PaperProof.jumpSegment_derivWithin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:38.008677+00:00
-- url     : https://prove2.me/theorems/0eaa3ff7-ad90-59c0-8139-267aff58612a
-- title:
--   Paper Proof: jump Segment deriv Within
-- statement:
--   Both one-sided affine derivatives equal the same constant cell slope.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L113-L116
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L113-L116

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000

theorem UnitaryProducts.PaperProof.jumpSegment_derivWithin (A B : 𝕄) {s : ℝ} (hs : s ∈ J) :
    derivWithin (jumpSegment A B) J s = B - A := by sorry
