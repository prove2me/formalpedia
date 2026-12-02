-- Prove2me | Theorems.hex_14.hex_b9.Thm_UnitaryProducts_PaperProof_thm_fine_steps_sup
-- name    : UnitaryProducts.PaperProof.thm_fine_steps_sup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:55.119923+00:00
-- url     : https://prove2.me/theorems/14b95b22-3dd0-5f35-acdb-eb9840fe7110
-- title:
--   Paper Proof: thm fine steps sup
-- statement:
--   Theorem 3.6 (`thm:fine-steps`): Duhamel,
--   in supremum form for arbitrary nondecreasing checkpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L211-L233
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L211-L233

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

theorem UnitaryProducts.PaperProof.thm_fine_steps_sup {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1) (hH : IsTimeDepHamiltonian H)
    (F : ℝ → ℝ) (hodd : ∀ x, F (-x) = -F x) (n : ℕ) (s : ℕ → ℝ)
    (hs : IsCheckpointPartition n s) :
    let M := fun j ↦ H ((s j + s (j + 1)) / 2)
    let G := fun j ↦ (levelFunctionData F).1 (M j)
    ‖midpointProductOver ((levelFunctionData F).2 H) T n s - evolution H T T‖ ≤
      T * maxCellError H G n s := by sorry
