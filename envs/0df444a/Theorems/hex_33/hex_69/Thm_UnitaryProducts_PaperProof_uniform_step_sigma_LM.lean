-- Prove2me | Theorems.hex_33.hex_69.Thm_UnitaryProducts_PaperProof_uniform_step_sigma_LM
-- name    : UnitaryProducts.PaperProof.uniform_step_sigma_LM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:31.150489+00:00
-- url     : https://prove2.me/theorems/33692553-0fa5-59f7-b9ed-02306da18f0b
-- title:
--   Paper Proof: uniform step sigma LM
-- statement:
--   Lemma A.3 bounds each of the N adjacent sample increments.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformComparison.lean#L38-L84
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformComparison.lean#L38-L84

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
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

theorem UnitaryProducts.PaperProof.uniform_step_sigma_LM [NeZero d] {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L M : ℝ} (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ L)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖Hd t - Hd s‖ ≤ M * |t - s|)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w)
    (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
    let Yb := fun s ↦ frameOp ((T / N) • H s) (Hd s)
    ‖Yb ((j : ℝ) / N) - Yb (((j : ℝ) - 1) / N)‖ ≤
      (frameBound w * M + 2 * frameLip w * (T / N) * L ^ 2) / N := by sorry
