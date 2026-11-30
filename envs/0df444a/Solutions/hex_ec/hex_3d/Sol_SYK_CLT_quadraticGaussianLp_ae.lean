-- Prove2me | solution 1 for SYK.CLT.quadraticGaussianLp_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:57.247584+00:00
-- url     : https://prove2.me/submissions/a06fc621-2c4f-4842-95aa-bb283c7a7973

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_46.hex_0a.Thm_SYK_CLT_hermiteMulti_single_two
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
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos SYK.Probability
namespace SYK.CLT
private theorem hermite_sum_ae {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (fun g => (∑ i : ι, hermiteLp (Pi.single i 2) :
      Lp ℝ 2 (gaussianCouplings ι)) g) =ᵐ[gaussianCouplings ι]
      fun g => ∑ i : ι, (g i ^ 2 - 1) := by
  classical
  have h (i : ι) := (hermiteMulti_memLp_two (Pi.single i 2)).coeFn_toLp
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : ι => hermiteLp (Pi.single i 2)), Filter.eventually_all.mpr h]
    with g hsum hg
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (hermiteLp (Pi.single i 2)) g = hermiteMulti (Pi.single i 2) g
    from hg i]
  exact hermiteMulti_single_two i g
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    (quadraticGaussianLp ι : (ι → ℝ) → ℝ) =ᵐ[gaussianCouplings ι]
      fun g => (Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, centeredGaussianSquare (g i) := by
  classical
  have hsum := hermite_sum_ae (ι := ι)
  have hsmul := Lp.coeFn_smul
    (Real.sqrt (2 * (Fintype.card ι : ℝ)))⁻¹
    (∑ i : ι, hermiteLp (Pi.single i 2) : Lp ℝ 2 (gaussianCouplings ι))
  filter_upwards [hsum, hsmul] with g hg hs
  change (quadraticGaussianLp ι) g = _ at hs
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hs]
  rw [hg]
  simp only [centeredGaussianSquare]
  rw [← Finset.sum_div]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring
end SYK.CLT
