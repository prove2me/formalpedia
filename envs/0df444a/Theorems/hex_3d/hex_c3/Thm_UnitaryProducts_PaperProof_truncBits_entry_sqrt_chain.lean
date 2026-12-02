-- Prove2me | Theorems.hex_3d.hex_c3.Thm_UnitaryProducts_PaperProof_truncBits_entry_sqrt_chain
-- name    : UnitaryProducts.PaperProof.truncBits_entry_sqrt_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:16.447197+00:00
-- url     : https://prove2.me/theorems/3dc31be0-6cea-54bd-b6e3-c744c6ab257f
-- title:
--   Paper Proof: trunc Bits entry sqrt chain
-- statement:
--   Proof of Example 3.2(ii): the literal square-root chain for one complex entry.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L105-L130
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExTruncationBits.lean#L105-L130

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

theorem UnitaryProducts.PaperProof.truncBits_entry_sqrt_chain (k : ℕ) (z : ℂ) :
    let e := z - truncBitsC k z
    ‖e‖ = Real.sqrt (e.re ^ 2 + e.im ^ 2) ∧
    Real.sqrt (e.re ^ 2 + e.im ^ 2) < Real.sqrt (2 * ((4 : ℝ)^k)⁻¹) ∧
    Real.sqrt (2 * ((4 : ℝ)^k)⁻¹) = Real.sqrt 2 * ((2 : ℝ)^k)⁻¹ := by sorry
