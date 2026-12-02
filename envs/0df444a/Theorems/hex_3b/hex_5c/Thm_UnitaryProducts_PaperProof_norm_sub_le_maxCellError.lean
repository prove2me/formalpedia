-- Prove2me | Theorems.hex_3b.hex_5c.Thm_UnitaryProducts_PaperProof_norm_sub_le_maxCellError
-- name    : UnitaryProducts.PaperProof.norm_sub_le_maxCellError
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:50.40309+00:00
-- url     : https://prove2.me/theorems/3b5c8f27-1fbc-5de4-bdc8-507dba03e442
-- title:
--   Paper Proof: norm sub le max Cell Error
-- statement:
--   The largest cell error bounds every point in every open cell.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L115-L120
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L115-L120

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

theorem UnitaryProducts.PaperProof.norm_sub_le_maxCellError {H : ℝ → 𝕄} (hreg : IsRegulated H 0 1)
    {n : ℕ} {s : ℕ → ℝ} (hs : IsCheckpointPartition n s) (G : ℕ → 𝕄)
    {j : ℕ} (hj : j < n) {x : ℝ} (hx : x ∈ Ioo (s j) (s (j + 1))) :
    ‖H x - G j‖ ≤ maxCellError H G n s := by sorry
