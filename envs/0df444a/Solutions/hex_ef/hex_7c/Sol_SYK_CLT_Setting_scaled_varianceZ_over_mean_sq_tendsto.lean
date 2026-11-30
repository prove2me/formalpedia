-- Prove2me | solution 1 for SYK.CLT.Setting.scaled_varianceZ_over_mean_sq_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:52.760774+00:00
-- url     : https://prove2.me/submissions/aef28efe-8908-48cf-85e9-b800ddff4027

module
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Theorems.hex_b0.hex_50.Thm_SYK_CLT_Setting_scaled_varianceY_pi_tendsto
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_c2.hex_65.Thm_SYK_CLT_Setting_partition_moments
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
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


section
public section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem Setting.varianceZ_eq_mean_sq_varianceY_pi {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) :
    S.varianceZ β n = (S.meanZ β n) ^ 2 *
      variance (fun g : InteractionIndex (S.N n) q → ℝ =>
        S.Y β n (WithLp.toLp 2 g))
        (gaussianCouplings (InteractionIndex (S.N n) q)) := by
  have hZ : S.Z β n = fun g => S.meanZ β n * S.Y β n g := by
    funext g
    simp only [Setting.Y]
    field_simp [(ne_of_gt (S.partition_moments β n).2.2)]
  rw [Setting.varianceZ, hZ, variance_const_mul]
  change (S.meanZ β n) ^ 2 *
      variance (S.Y β n)
        ((gaussianCouplings (InteractionIndex (S.N n) q)).map
          (MeasurableEquiv.toLp 2 (InteractionIndex (S.N n) q → ℝ))) = _
  rw [variance_map_equiv]
  rfl
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => S.fluctuationScale n ^ 2 * S.varianceZ β n /
        S.meanZ β n ^ 2) atTop
        (𝓝 (limitVariance q hFE.ℓ β : ℝ)) := by
  obtain ⟨βq, hβq, hvar⟩ := S.scaled_varianceY_pi_tendsto hFE
  refine ⟨βq, hβq, ?_⟩
  intro β hβ
  have heq (n : ℕ) : S.fluctuationScale n ^ 2 * S.varianceZ β n /
      S.meanZ β n ^ 2 =
      S.fluctuationScale n ^ 2 *
        variance (fun g : InteractionIndex (S.N n) q → ℝ =>
          S.Y β n (WithLp.toLp 2 g))
          (gaussianCouplings (InteractionIndex (S.N n) q)) := by
    rw [S.varianceZ_eq_mean_sq_varianceY_pi]
    field_simp [(ne_of_gt (S.partition_moments β n).2.2)]
  simpa only [heq] using hvar β hβ
end Setting
end SYK.CLT
