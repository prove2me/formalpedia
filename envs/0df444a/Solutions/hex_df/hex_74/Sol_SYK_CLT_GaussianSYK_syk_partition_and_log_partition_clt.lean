-- Prove2me | solution 1 for SYK.CLT.GaussianSYK.syk_partition_and_log_partition_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:18:43.308976+00:00
-- url     : https://prove2.me/submissions/475baac6-37df-425e-b039-89790b81c7c4

module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_32.hex_ab.Def_SYK_Main
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_eb.hex_23.Thm_SYK_CLT_partition_and_log_partition_clt
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.Setting.Y_zero
attribute [local simp] SYK.CLT.Setting.logFluctuation_zero
attribute [local simp] SYK.CLT.Setting.meanLogZ_zero
attribute [local simp] SYK.CLT.Setting.meanZ_zero
attribute [local simp] SYK.CLT.Setting.relativeFluctuation_zero
attribute [local simp] SYK.CLT.Setting.varianceZ_zero
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT SYK.CLT.GaussianSYK
noncomputable section
attribute [instance] Model.fintype Model.decidableEq Model.nonempty
variable {q : ℕ} (S : Model q)
namespace SYK.CLT.GaussianSYK
theorem _root_.solution (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧
      ∀ β : ℝ, |β| < βq → β ≠ 0 →
        PartitionCLTAt S hFE.ℓ β ∧ LogPartitionCLTAt S hFE.ℓ β := by
  let T : SYK.CLT.Setting q := {
    q_even := S.q_even, q_ge_four := S.q_ge_four, N := S.N,
    N_even := S.N_even, q_le_N := S.q_le_N, N_tendsto := S.N_tendsto,
    d := S.d, fintype := S.fintype, decidableEq := S.decidableEq,
    nonempty := S.nonempty,
    majorana := fun n ↦ {
      ψ := (S.majorana n).ψ,
      majorana_rel := (S.majorana n).anticommutation,
      self_adjoint := (S.majorana n).self_adjoint } }
  -- The disorder law, Hamiltonian, partition function, and means agree definitionally.
  let hT : SYK.CLT.AnnealedInput q T := {
    ℓ := hFE.ℓ, even := hFE.even, convex := hFE.convex,
    contDiff_one := hFE.contDiff_one, pressure_limit := hFE.pressure_limit,
    derivative_limit := hFE.derivative_limit, sign := hFE.sign }
  -- The imported variance equals the locally defined centered second-moment integral.
  have hvar (β : ℝ) (n : ℕ) : T.varianceZ β n = S.varianceZ β n :=
    variance_eq_integral (T.partition_moments β n).1.aemeasurable
  obtain ⟨βq, hβq, h⟩ := SYK.CLT.partition_and_log_partition_clt T hT
  refine ⟨βq, hβq, fun β hβ hβ0 ↦ ?_⟩
  have hb := h β hβ hβ0
  dsimp only [PartitionCLTAt, LogPartitionCLTAt]
  simp_rw [← hvar]
  exact ⟨⟨hb.2.1, hb.2.2.2⟩, hb.2.2.1⟩
end SYK.CLT.GaussianSYK
