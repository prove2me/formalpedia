-- Prove2me | Theorems.hex_26.hex_4f.Thm_UnitaryProducts_PaperProof_unit_residual_integral
-- name    : UnitaryProducts.PaperProof.unit_residual_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:26.865631+00:00
-- url     : https://prove2.me/theorems/264fc514-9f18-51a1-a63d-53fa4b7b8a6e
-- title:
--   Paper Proof: unit residual integral
-- statement:
--   Theorem 4.2: integrate the physical residual bound through the explicit
--   cell split and then evaluate the three moments. The norm integral remains in physical time; the
--   accompanying normalized
--   integrability statements feed the already established comparison identity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L723-L750
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L723-L750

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

theorem UnitaryProducts.PaperProof.unit_residual_integral [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ} (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ‖Hd u - Hd s‖ ≤ M * |u - s|)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T T H hH w) :
    let R := uniformPieceResidual T T H (uniformCorrectionPiece T T H Hd hH)
    let c₀ := frameBound w-frameBound (w/2)/2
    IntervalIntegrable R volume 0 1 ∧
    IntervalIntegrable (fun s ↦ ‖R s‖) volume 0 1 ∧
    (∫ t in (0 : ℝ)..T, ‖unitPhysicalResidual T H Hd hH t‖) ≤
      (T : ℝ)/(T : ℝ)^2 * (M/24+(c₀/4+1/64)*((T : ℝ)/T)*L^2) := by sorry
