-- Prove2me | solution 1 for UnitaryProducts.PaperProof.hamiltonian_jump_sum_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:22.51581+00:00
-- url     : https://prove2.me/submissions/70f559e7-21a6-450f-a5cd-5be40b44f4a7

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
public import Theorems.hex_a4.hex_31.Thm_UnitaryProducts_PaperProof_unitClockJump_norm_sum
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_b1.hex_1d.Thm_UnitaryProducts_PaperProof_affine_hamiltonian_sum_bound
public import Theorems.hex_8e.hex_6c.Thm_UnitaryProducts_PaperProof_canonical_cell_series_bounds
public import Theorems.hex_35.hex_b1.Thm_UnitaryProducts_PaperProof_contDiff_jumpSegment
public import Theorems.hex_0e.hex_aa.Thm_UnitaryProducts_PaperProof_jumpSegment_derivWithin
public import Theorems.hex_43.hex_73.Thm_UnitaryProducts_PaperProof_jumpSegment_frame_self_derivWithin
public import Theorems.hex_76.hex_de.Thm_UnitaryProducts_PaperProof_jumpSegment_second_derivWithin
public import Theorems.hex_70.hex_77.Thm_UnitaryProducts_PaperProof_width_jumpSegment
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_72.hex_2f.Thm_UnitaryProducts_continuousOn_of_norm_sub_le
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd : ℝ → 𝕄) (hH : ∀ s ∈ K, (H s).IsHermitian)
    (hd : ∀ s ∈ K, HasDerivWithinAt H (Hd s) K s)
    {h w : ℝ} (hlip : ∀ s ∈ K, ∀ t ∈ K, ‖Hd t - Hd s‖ ≤ h * |t - s|)
    (hw : w < 2 * π)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w) :
    (∑ j ∈ Finset.Icc 1 T, ‖unitClockJump H Hd T j‖) ≤
      (1 / T : ℝ) * (frameBound w * h + (2 * frameLip w) * unitSupNorm Hd ^ 2) := by
  have hw0 : 0 ≤ w := by simpa using hwidth 0 (Nat.zero_le T) (0 : Fin d) 0
  have hbd : ∀ s ∈ K, ‖Hd s‖ ≤ unitSupNorm Hd :=
    fun _ hs ↦ norm_le_unitSupNorm (continuousOn_of_norm_sub_le hlip) hs
  rw [unitClockJump_norm_sum]
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply affine_hamiltonian_sum_bound hT H Hd hH hd hbd hlip hw0 hw
    (mul_nonneg (by norm_num) (frameLip_nonneg hw0)) hwidth
  intro j hj s hs
  let A := H ((j : ℝ) / T)
  let B := H (((j : ℝ) + 1) / T)
  have ha := walkCubic_sample (N := T) hj.le
  have hb : ((j : ℝ) + 1) / T ∈ K := by
    simpa only [Nat.cast_succ] using walkCubic_sample hj
  have hA : A.IsHermitian := hH _ ha
  have hB : B.IsHermitian := hH _ hb
  have hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w := hwidth j hj.le
  have hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w := by
    simpa only [Nat.cast_add, Nat.cast_one] using hwidth (j + 1) hj
  have hcurve := canonical_cell_series_bounds hw0 hw
    (fun u _ ↦ isHermitian_jumpSegment hA hB u)
    (fun u hu ↦ width_jumpSegment hA hB hAw hBw hu)
    ((contDiff_jumpSegment A B).of_le (by simp)).contDiffOn
  have hpoint := (hcurve.2 s hs).1
  rw [jumpSegment_frame_self_derivWithin A B hs,
    jumpSegment_second_derivWithin A B hs,
    jumpSegment_derivWithin A B hs] at hpoint
  simpa only [norm_zero, mul_zero, zero_add] using hpoint
end UnitaryProducts.PaperProof
