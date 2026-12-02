-- Prove2me | Theorems.hex_29.hex_69.Thm_UnitaryProducts_PaperProof_truncBits_error_chain
-- name    : UnitaryProducts.PaperProof.truncBits_error_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:21.463987+00:00
-- url     : https://prove2.me/theorems/296955d3-42f6-585c-9543-695e5cadbbc4
-- title:
--   Paper Proof: trunc Bits error chain
-- statement:
--   Proof of Example 3.2(ii): the displayed scalar absolute-value loss and strict dyadic bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L163-L167
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L163-L167

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.truncBits_error_chain (k : ℕ) (x : ℝ) :
    |x - truncBits k x| = |x| - |truncBits k x| ∧
      |x| - |truncBits k x| < ((2 : ℝ)^k)⁻¹ := by sorry
