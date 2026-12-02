-- Prove2me | Theorems.hex_06.hex_96.Thm_UnitaryProducts_PaperProof_uniform_corrector_norm_LM
-- name    : UnitaryProducts.PaperProof.uniform_corrector_norm_LM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:03.553687+00:00
-- url     : https://prove2.me/theorems/06963697-88f7-5f7c-8ca3-ca269e2f0998
-- title:
--   Paper Proof: uniform corrector norm LM
-- statement:
--   The quadratic corrector profile at every sample cell.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L138-L157
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L138-L157

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace

theorem UnitaryProducts.PaperProof.uniform_corrector_norm_LM [NeZero d] {T : ℝ} (hT : 0 ≤ T)
    (N : ℕ) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    {L : ℝ}
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : AllSampleWidth T N H hH w) {j : ℤ} (hr : 0 ≤ j ∧ j ≤ (N : ℤ))
    (hbd : ‖Hd ((j : ℝ) / N)‖ ≤ L)
    {t : ℝ} :
    ‖allSampleCorrectorFamily T N H Hd hH j t‖ ≤
      (frameBound w - frameBound (w / 2) / 2 + t ^ 2 / 2) *
        (T / (N : ℝ) ^ 2) * L := by sorry
