-- Prove2me | Theorems.hex_1a.hex_b9.Thm_UnitaryProducts_PaperProof_lem_cell
-- name    : UnitaryProducts.PaperProof.lem_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:43.772575+00:00
-- url     : https://prove2.me/theorems/1ab9bf1d-cde8-50f8-850b-c23cb13152bc
-- title:
--   Paper Proof: lem cell
-- statement:
--   **Lemma A.1** (`lem:cell`): the corrector has the end value of Definition 4.1
--   and the closed cosecant center bound, including its value at width zero. The chosen extension is
--   differentiable also at the two cell endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L119-L133
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L119-L133

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.lem_cell {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwidth : HasSpectralWidth Ω w) (D : 𝕄) :
    let Φ := paperFrameOp Ω D
    let c₀ := cellConstant w
    ∃ Y : ℝ → 𝕄,
      ContDiffOn ℝ 1 Y (Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ) ∧
      Y (-1 / 2) = Φ ∧ Y (1 / 2) = Φ ∧
      ‖Y 0‖ ≤ c₀ * ‖D‖ ∧
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖Y τ‖ ≤ ‖Y 0‖ + τ ^ 2 * ‖D‖ / 2) := by sorry
