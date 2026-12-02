-- Prove2me | Theorems.hex_28.hex_f8.Thm_UnitaryProducts_PaperProof_maxCellError_le
-- name    : UnitaryProducts.PaperProof.maxCellError_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:49.387263+00:00
-- url     : https://prove2.me/theorems/28f8cf31-4e2e-577c-94fa-ecabb7464ebf
-- title:
--   Paper Proof: max Cell Error le
-- statement:
--   A nonnegative uniform pointwise error bounds the largest cell supremum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L123-L131
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L123-L131

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.maxCellError_le {H : ℝ → 𝕄} {n : ℕ} {s : ℕ → ℝ}
    (hs : IsCheckpointPartition n s) (G : ℕ → 𝕄) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)), ‖H x - G j‖ ≤ ε) :
    maxCellError H G n s ≤ ε := by sorry
