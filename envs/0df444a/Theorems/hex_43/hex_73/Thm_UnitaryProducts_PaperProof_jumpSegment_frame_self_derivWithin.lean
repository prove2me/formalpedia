-- Prove2me | Theorems.hex_43.hex_73.Thm_UnitaryProducts_PaperProof_jumpSegment_frame_self_derivWithin
-- name    : UnitaryProducts.PaperProof.jumpSegment_frame_self_derivWithin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:36.127156+00:00
-- url     : https://prove2.me/theorems/4373e675-bcc4-5730-90c7-51a72a375fe2
-- title:
--   Paper Proof: jump Segment frame self deriv Within
-- statement:
--   The self-curve end value on an affine segment has the same within
--   derivative as the expression with its constant slope substituted.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L132-L138
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L132-L138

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

theorem UnitaryProducts.PaperProof.jumpSegment_frame_self_derivWithin (A B : 𝕄) {s : ℝ} (hs : s ∈ J) :
    derivWithin (fun t ↦ frameOp (jumpSegment A B t)
      (derivWithin (jumpSegment A B) J t)) J s =
      derivWithin (fun t ↦ frameOp (jumpSegment A B t) (B - A)) J s := by sorry
