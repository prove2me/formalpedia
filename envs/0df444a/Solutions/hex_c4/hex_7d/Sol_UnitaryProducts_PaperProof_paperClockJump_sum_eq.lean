-- Prove2me | solution 1 for UnitaryProducts.PaperProof.paperClockJump_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:35:32.472164+00:00
-- url     : https://prove2.me/submissions/bcc3fb33-918b-4667-97eb-47867947d29e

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
public import Theorems.hex_5e.hex_61.Thm_UnitaryProducts_Paper_paperFrameOp_eq_series
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample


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
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T : ℕ}
    (H Hd : ℝ → 𝕄) (hH : ∀ s ∈ K, (H s).IsHermitian)
    {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w) :
    (∑ j ∈ Finset.Icc 1 T, ‖paperClockJump H Hd T j‖) =
      ∑ j ∈ Finset.Icc 1 T, ‖unitClockJump H Hd T j‖ := by
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hj1, hjT⟩ := Finset.mem_Icc.mp hj
  have hjm : j - 1 ≤ T := (Nat.sub_le j 1).trans hjT
  have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj1, Nat.cast_one]
  unfold paperClockJump unitClockJump
  rw [paperFrameOp_eq_series (hH _ (walkCubic_sample hjT)) hw (hwidth j hjT)]
  rw [← hsub, paperFrameOp_eq_series (hH _ (walkCubic_sample hjm)) hw (hwidth (j - 1) hjm)]
end UnitaryProducts.PaperProof
