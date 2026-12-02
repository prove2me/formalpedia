-- Prove2me | Theorems.hex_27.hex_54.Thm_UnitaryProducts_PaperProof_unified_jump_sum_bound
-- name    : UnitaryProducts.PaperProof.unified_jump_sum_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:52.371159+00:00
-- url     : https://prove2.me/theorems/27544571-1bb5-5f52-acb2-d012d3ce3b5f
-- title:
--   Paper Proof: unified jump sum bound
-- statement:
--   Integrate Lemma A.3 on each mesh interval and then sum. The two
--   inequalities instantiate the common chain in the C² jump bound in Theorem 4.6.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropJumps.lean#L137-L205
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PropJumps.lean#L137-L205

module
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_5a.hex_ac.Def_UnitaryProducts_Walks_WalkScalarCut
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Units
public import Definitions.hex_ac.hex_98.Def_UnitaryProducts_Prose_WalkComparisonJRS
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_1a.hex_06.Def_UnitaryProducts_PaperProof_ThmTransfer
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Prose
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1

theorem UnitaryProducts.PaperProof.unified_jump_sum_bound {T : ℕ} (hT : 0 < T)
    (H Hd W : ℝ → 𝕄) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hH : ∀ s ∈ K, (H s).IsHermitian)
    (hwidth : ∀ s (hs : s ∈ K), ∀ p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w)
    (hd : ∀ s ∈ K, HasDerivWithinAt H (Hd s) K s)
    (hcH : ContDiffOn ℝ 2 H K)
    (hcW : ContDiffOn ℝ 1 W K) (hlog : ∀ s ∈ K, evol (H s) 1 = W s) :
    let Hdd := derivWithin Hd K
    let Wd := derivWithin W K
    let g := fun s ↦ frameBound w * ‖Hdd s‖ + (2 * frameLip w) * ‖Wd s‖ * ‖Hd s‖ +
      (frameBound w - frameBound 0) * ‖Hd s‖ ^ 2
    (∑ j ∈ Finset.Icc 1 T, ‖unitClockJump H Hd T j‖) ≤
      (1 / T : ℝ) * ∫ s in (0 : ℝ)..1, g s ∧
    (1 / T : ℝ) * (∫ s in (0 : ℝ)..1, g s) ≤
      (1 / T : ℝ) * (frameBound w * unitSupNorm Hdd +
        (2 * frameLip w) * unitSupNorm Wd * unitSupNorm Hd +
        (frameBound w - frameBound 0) * unitSupNorm Hd ^ 2) := by sorry
