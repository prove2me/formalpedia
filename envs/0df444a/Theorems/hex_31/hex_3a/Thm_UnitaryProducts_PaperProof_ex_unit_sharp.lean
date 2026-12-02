-- Prove2me | Theorems.hex_31.hex_3a.Thm_UnitaryProducts_PaperProof_ex_unit_sharp
-- name    : UnitaryProducts.PaperProof.ex_unit_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:20:35.419278+00:00
-- url     : https://prove2.me/theorems/313aaef1-2a33-5fb6-a7a2-40d7f10ebdb5
-- title:
--   Paper Proof: ex unit sharp
-- statement:
--   **Example 4.3** (`ex:unit-sharp`): the quadratic diagonal Hamiltonian
--   satisfies the unit-step hypotheses with `h = w = 2`. The two errors are the
--   paper's displayed sine expressions, with their asymptotic equivalent and limit.
--   The errors compare the canonical continuous evolution with the rounded evolution
--   and with the unphased unit-step product, respectively.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitExamples.lean#L191-L215
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitExamples.lean#L191-L215

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.ex_unit_sharp (T : ℕ) (hT : 2 ≤ T) :
    let H := sharpFamily
    IsTimeDepHamiltonian H ∧
    HasLipschitzDerivative H (derivWithin H (Icc (0 : ℝ) 1)) 2 ∧
    HasSampleWidth H T 2 ∧
    ‖roundedEvolution H T T - evolution H T T‖ = 2 * Real.sin (1 / (12 * T)) ∧
    ‖(unitProduct H T).1 - evolution H T T‖ = 2 * Real.sin (1 / 4 - 1 / (12 * T)) ∧
    Asymptotics.IsEquivalent atTop
      (fun N : ℕ ↦ 2 * Real.sin (1 / (12 * (N : ℝ))))
      (fun N : ℕ ↦ 1 / (6 * (N : ℝ))) ∧
    Tendsto (fun N : ℕ ↦ 2 * Real.sin (1 / 4 - 1 / (12 * (N : ℝ))))
      atTop (𝓝 (2 * Real.sin (1 / 4))) := by sorry
