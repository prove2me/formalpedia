-- Prove2me | solution 1 for SYK.CLT.Setting.integral_logLinearError
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:08:10.304536+00:00
-- url     : https://prove2.me/submissions/f9c39c4a-e6f9-4e62-aab0-597065a8d11d

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Theorems.hex_ce.hex_b5.Thm_SYK_CLT_Setting_Y_integrable
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_7e.hex_02.Thm_SYK_CLT_Setting_integral_Y
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_5d.hex_1b.Thm_SYK_CLT_Setting_log_Y_integrable
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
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
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    (∫ g, S.logLinearError β n g ∂standardGaussianMeasure (S.N n) q) =
      -(∫ g, Real.log (S.Y β n g) ∂standardGaussianMeasure (S.N n) q) := by
  have hsub : (∫ g, S.logLinearError β n g
      ∂standardGaussianMeasure (S.N n) q) =
    (∫ g, S.Y β n g - 1 ∂standardGaussianMeasure (S.N n) q) -
      (∫ g, Real.log (S.Y β n g)
        ∂standardGaussianMeasure (S.N n) q) := by
    exact integral_sub ((S.Y_integrable β n).sub (integrable_const (1 : ℝ)))
      (S.log_Y_integrable β n)
  rw [hsub, integral_sub (S.Y_integrable β n) (integrable_const (1 : ℝ))]
  have hμ : (standardGaussianMeasure (S.N n) q).real Set.univ = 1 := by simp
  simp only [integral_const, hμ, one_smul]
  have hY := S.integral_Y β n
  rw [hY]
  ring
end Setting
end SYK.CLT
