-- Prove2me | Theorems.hex_00.hex_ff.Thm_UnitaryProducts_PaperProof_cell_series_solution
-- name    : UnitaryProducts.PaperProof.cell_series_solution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:35:26.270672+00:00
-- url     : https://prove2.me/theorems/00ffecfa-99c0-5210-a370-b35db0374642
-- title:
--   Paper Proof: cell series solution
-- statement:
--   The operator-series construction gives a continuously differentiable local corrector,
--   its equation, equal end values, center bound, and growth from its actual center. The residual
--   identity is stated separately in Section 4.
--   `frameOp Ω D` is the single multiplier defined in Section 4.1;
--   `frameOp_eq_paper_value` identifies it with its eigenbasis entries.
--   The center constant uses the cosecant formula of Theorem 4.2, including its
--   continuous value at zero; its positive Taylor series supplies the norm bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L85-L114
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L85-L114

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

theorem UnitaryProducts.PaperProof.cell_series_solution {w : ℝ} (hw₀ : 0 ≤ w) (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    let Φ := frameOp Ω D
    let c₀ := cellConstant w
    ∃ Y : ℝ → 𝕄,
      ContDiffOn ℝ 1 Y (Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ) ∧
      Y (-1 / 2) = Φ ∧ Y (1 / 2) = Φ ∧
      ‖Y 0‖ ≤ c₀ * ‖D‖ ∧
      (∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖Y τ‖ ≤ ‖Y 0‖ + τ ^ 2 * ‖D‖ / 2) := by sorry
