-- Prove2me | solution 1 for SYK.CLT.realPartitionFunction_moments
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:00.094176+00:00
-- url     : https://prove2.me/submissions/c11063f0-523d-440f-96c0-cb0eff385447

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_5d.hex_cd.Thm_SYK_CLT_realPartitionFunction_ge_one
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_b0.hex_f5.Thm_SYK_CLT_exists_realPartitionFunction_exp_bound
public import Theorems.hex_55.hex_78.Thm_SYK_CLT_realPartitionFunction_continuous
public import Theorems.hex_a7.hex_d5.Thm_SYK_GaussianConcentration_integrable_exp_mul_norm
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]
namespace SYK.CLT
theorem _root_.solution [Nonempty d] (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ) :
    MemLp (realPartitionFunction P M β) 2 (standardGaussianMeasure P.N P.q) ∧
      Integrable (fun g ↦ Real.log (realPartitionFunction P M β g))
        (standardGaussianMeasure P.N P.q) ∧
      0 < (∫ g, realPartitionFunction P M β g ∂standardGaussianMeasure P.N P.q) := by
  let μ := standardGaussianMeasure P.N P.q
  obtain ⟨C, hC, hbound⟩ :=
    exists_realPartitionFunction_exp_bound P M β
  have hcont : Continuous (realPartitionFunction P M β) := realPartitionFunction_continuous P M β
  have hsq : Integrable (fun g ↦ (realPartitionFunction P M β g) ^ 2) μ := by
    have hexp : Integrable (fun g : CouplingSpace P.N P.q ↦
        Real.exp ((2 * C) * ‖g‖)) μ :=
      GaussianConcentration.integrable_exp_mul_norm (2 * C)
    apply hexp.mono' (hcont.pow 2).aestronglyMeasurable
    filter_upwards [] with g
    have hZ0 : 0 ≤ realPartitionFunction P M β g :=
      (by norm_num : (0 : ℝ) ≤ 1).trans (realPartitionFunction_ge_one P M β g)
    have hb : realPartitionFunction P M β g ≤ Real.exp (C * ‖g‖) := hbound g
    have hpow : (realPartitionFunction P M β g) ^ 2 ≤ Real.exp ((2 * C) * ‖g‖) := by
      calc
        _ ≤ (Real.exp (C * ‖g‖)) ^ 2 :=
          pow_le_pow_left₀ hZ0 hb 2
        _ = Real.exp ((2 * C) * ‖g‖) := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
    simpa [Pi.pow_apply, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (realPartitionFunction P M β g))] using hpow
  have hlp : MemLp (realPartitionFunction P M β) 2 μ :=
    (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 hsq
  have hnorm : Integrable (fun g : CouplingSpace P.N P.q ↦ ‖g‖) μ := by
    have hexp := GaussianConcentration.integrable_exp_mul_norm (ι := InteractionIndex P.N P.q) 1
    apply hexp.mono' (by fun_prop)
    filter_upwards [] with g
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), one_mul]
    linarith [Real.add_one_le_exp ‖g‖]
  have hlog : Integrable (fun g ↦ Real.log (realPartitionFunction P M β g)) μ := by
    apply (hnorm.const_mul C).mono'
      ((Real.measurable_log.comp hcont.measurable).aestronglyMeasurable)
    filter_upwards [] with g
    have hlog0 := Real.log_nonneg (realPartitionFunction_ge_one P M β g)
    have hlogC : Real.log (realPartitionFunction P M β g) ≤ C * ‖g‖ :=
      (Real.log_le_iff_le_exp
        (lt_of_lt_of_le zero_lt_one (realPartitionFunction_ge_one P M β g))).2
        (by exact hbound g)
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (mul_nonneg hC (norm_nonneg _))] using hlogC
  have hmean : 0 < (∫ g, realPartitionFunction P M β g ∂standardGaussianMeasure P.N P.q) := by
    have hZint : Integrable (realPartitionFunction P M β) μ := hlp.integrable (by norm_num)
    have hone : (1 : ℝ) ≤
        (∫ g, realPartitionFunction P M β g ∂standardGaussianMeasure P.N P.q) := by
      change (1 : ℝ) ≤ ∫ g, realPartitionFunction P M β g ∂μ
      calc
        (1 : ℝ) = ∫ _g, (1 : ℝ) ∂μ := by simp [μ]
        _ ≤ ∫ g, realPartitionFunction P M β g ∂μ :=
          integral_mono (integrable_const _) hZint (realPartitionFunction_ge_one P M β)
    linarith
  exact ⟨hlp, hlog, hmean⟩
end SYK.CLT
