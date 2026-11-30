-- Prove2me | solution 1 for SYK.CLT.Setting.integral_log_Y_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:53.247005+00:00
-- url     : https://prove2.me/submissions/657adb41-c75d-4656-af08-28d123988cc2

module
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Definitions.hex_9a.hex_75.Def_SYK_CLT_Log_EventBound
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
public import Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
public import Theorems.hex_44.hex_b7.Thm_SYK_CLT_Setting_integral_logLinearError_le_variance_tail
public import Theorems.hex_ec.hex_20.Thm_SYK_CLT_Setting_cubed_scale_Y_lt_half_bounded
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_e6.hex_4e.Thm_SYK_CLT_Setting_integral_logLinearError
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_c3.hex_0a.Thm_SYK_CLT_Setting_logLinearError_nonneg
public import Theorems.hex_66.hex_65.Thm_SYK_CLT_Setting_log_meanZ_le_linear_eventually
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_b0.hex_50.Thm_SYK_CLT_Setting_scaled_varianceY_pi_tendsto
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
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
namespace SYK.CLT
private theorem Setting.N_le_fluctuationScale {q : ℕ} (S : Setting q) (n : ℕ) :
    (S.N n : ℝ) ≤ S.fluctuationScale n := by
  have hN : (1 : ℝ) ≤ S.N n := by
    exact_mod_cast (show 1 ≤ S.N n from
      le_trans (by decide : 1 ≤ 4) (S.q_ge_four.trans (S.q_le_N n)))
  have he : q / 2 - 1 ≠ 0 := by
    have hq := S.q_ge_four
    omega
  exact le_self_pow₀ hN he
private theorem Setting.varianceY_eq_varianceY_pi {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) :
    variance (S.Y β n) (standardGaussianMeasure (S.N n) q) =
      variance (fun g : InteractionIndex (S.N n) q → ℝ =>
        S.Y β n (WithLp.toLp 2 g))
        (gaussianCouplings (InteractionIndex (S.N n) q)) := by
  change variance (S.Y β n)
    ((gaussianCouplings (InteractionIndex (S.N n) q)).map
      (MeasurableEquiv.toLp 2 (InteractionIndex (S.N n) q → ℝ))) = _
  rw [variance_map_equiv]
  rfl
private theorem Setting.scaled_varianceY_tendsto {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => S.fluctuationScale n ^ 2 *
        variance (S.Y β n) (standardGaussianMeasure (S.N n) q))
        atTop (𝓝 (limitVariance q hFE.ℓ β : ℝ)) := by
  obtain ⟨βq, hβq, hvar⟩ := S.scaled_varianceY_pi_tendsto hFE
  refine ⟨βq, hβq, ?_⟩
  intro β hβ
  simpa only [S.varianceY_eq_varianceY_pi] using hvar β hβ
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq → β ≠ 0 →
      (fun n => ∫ g, Real.log (S.Y β n g)
        ∂standardGaussianMeasure (S.N n) q) =O[atTop]
        (fun n => ((S.N n : ℝ) ^ (2 * (q / 2 - 1)))⁻¹) := by
  obtain ⟨rv, hrv, hv⟩ := S.scaled_varianceY_tendsto hFE
  obtain ⟨rt, hrt, ht⟩ := S.cubed_scale_Y_lt_half_bounded hFE
  refine ⟨min rv rt, lt_min hrv hrt, ?_⟩
  intro β hβ _hβ0
  have hβv := lt_of_lt_of_le hβ (min_le_left rv rt)
  have hβt := lt_of_lt_of_le hβ (min_le_right rv rt)
  obtain ⟨T, hT, htail⟩ := ht β hβt
  obtain ⟨A, hA, hlog⟩ := S.log_meanZ_le_linear_eventually hFE β
  let V : ℝ := (limitVariance q hFE.ℓ β : ℝ) + 1
  have hvar := (hv β hβv).eventually_lt_const
    (lt_add_one (limitVariance q hFE.ℓ β : ℝ))
  apply Asymptotics.IsBigO.of_bound (2 * V + A * T)
  filter_upwards [htail, hlog, hvar] with n hnT hnA hnV
  have hs : 0 < S.fluctuationScale n := by
    have hN : (0 : ℝ) < S.N n := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4)
        (S.q_ge_four.trans (S.q_le_N n))
    exact pow_pos hN _
  have hAn : Real.log (S.meanZ β n) ≤ A * S.fluctuationScale n :=
    hnA.trans (mul_le_mul_of_nonneg_left (S.N_le_fluctuationScale n) hA)
  have htailbound : S.fluctuationScale n ^ 2 * Real.log (S.meanZ β n) *
      (standardGaussianMeasure (S.N n) q).real
        {g | S.Y β n g < (1 / 2 : ℝ)} ≤ A * T := by
    calc
      _ ≤ S.fluctuationScale n ^ 2 * (A * S.fluctuationScale n) *
          (standardGaussianMeasure (S.N n) q).real
            {g | S.Y β n g < (1 / 2 : ℝ)} :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAn (sq_nonneg _)) measureReal_nonneg
      _ = A * (S.fluctuationScale n ^ 3 *
          (standardGaussianMeasure (S.N n) q).real
            {g | S.Y β n g < (1 / 2 : ℝ)}) := by ring
      _ ≤ A * T := mul_le_mul_of_nonneg_left hnT hA
  have hbound := mul_le_mul_of_nonneg_left
    (S.integral_logLinearError_le_variance_tail β n)
    (sq_nonneg (S.fluctuationScale n))
  have herr : S.fluctuationScale n ^ 2 *
      (∫ g, S.logLinearError β n g ∂standardGaussianMeasure (S.N n) q) ≤
      2 * V + A * T := by
    calc
      _ ≤ S.fluctuationScale n ^ 2 *
          (2 * variance (S.Y β n) (standardGaussianMeasure (S.N n) q) +
            Real.log (S.meanZ β n) *
              (standardGaussianMeasure (S.N n) q).real
                {g | S.Y β n g < (1 / 2 : ℝ)}) := hbound
      _ = 2 * (S.fluctuationScale n ^ 2 *
          variance (S.Y β n) (standardGaussianMeasure (S.N n) q)) +
            S.fluctuationScale n ^ 2 * Real.log (S.meanZ β n) *
              (standardGaussianMeasure (S.N n) q).real
                {g | S.Y β n g < (1 / 2 : ℝ)} := by ring
      _ ≤ 2 * V + A * T :=
        add_le_add (mul_le_mul_of_nonneg_left hnV.le (by norm_num)) htailbound
  have hnorm : ‖∫ g, Real.log (S.Y β n g)
      ∂standardGaussianMeasure (S.N n) q‖ =
      ∫ g, S.logLinearError β n g ∂standardGaussianMeasure (S.N n) q := by
    rw [← norm_neg, ← S.integral_logLinearError, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (S.logLinearError_nonneg β n))]
  have hpow : (S.N n : ℝ) ^ (2 * (q / 2 - 1)) =
      S.fluctuationScale n ^ 2 := by
    rw [Nat.mul_comm 2, pow_mul]
    rfl
  rw [hnorm, hpow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))]
  rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hs)]
  simpa only [mul_comm] using herr
end Setting
end SYK.CLT
