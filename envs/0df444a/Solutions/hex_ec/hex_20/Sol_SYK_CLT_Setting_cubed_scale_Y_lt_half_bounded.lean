-- Prove2me | solution 1 for SYK.CLT.Setting.cubed_scale_Y_lt_half_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:09.269773+00:00
-- url     : https://prove2.me/submissions/973038fb-7ca8-4878-84ee-d0bedf128588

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
public import Theorems.hex_a7.hex_be.Thm_SYK_CLT_Setting_Y_lt_half_le_moments
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_c6.hex_64.Thm_SYK_CLT_Setting_higherChaosRemainderLp_le_power
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_48.hex_d0.Thm_SYK_CLT_Setting_secondChaosScaledCoefficient_tendsto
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
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        S.fluctuationScale n ^ 3 *
          (standardGaussianMeasure (S.N n) q).real
            {g | S.Y β n g < (1 / 2 : ℝ)} ≤ C := by
  obtain ⟨r, hr, R, hR⟩ := S.higherChaosRemainderLp_le_power
  refine ⟨r, hr, ?_⟩
  intro β hβ
  let c : ℕ → ℝ := fun n =>
    β * deriv (fun b => Real.log (S.meanZ b n)) β /
      Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))
  let L := β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)
  have hc : Tendsto (fun n => S.fluctuationScale n * c n) atTop (𝓝 L) :=
    S.secondChaosScaledCoefficient_tendsto hFE β
  have hc4 := (hc.pow 4).eventually_lt_const (lt_add_one (L ^ 4))
  have ha : ((q / 2 - 1 : ℕ) : ℝ) = (q : ℝ) / 2 - 1 := by
    have hq := S.q_ge_four
    have he : q / 2 * 2 = q := Nat.div_mul_cancel (even_iff_two_dvd.mp S.q_even)
    have he' : (q / 2 : ℕ) * (2 : ℝ) = (q : ℝ) := by exact_mod_cast he
    rw [Nat.cast_sub (by omega : 1 ≤ q / 2), Nat.cast_one]
    linarith
  refine ⟨3840 * (L ^ 4 + 1) + 16 * |R|, by positivity, ?_⟩
  filter_upwards [hc4] with n hn
  have hN : (0 : ℝ) < S.N n := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4)
      (S.q_ge_four.trans (S.q_le_N n))
  have hs : 1 ≤ S.fluctuationScale n :=
    (show (1 : ℝ) ≤ S.N n by exact_mod_cast
      (show 1 ≤ S.N n by have := S.q_le_N n; have := S.q_ge_four; omega)).trans
        (S.N_le_fluctuationScale n)
  have hpower : S.fluctuationScale n ^ 3 *
      (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1)) = 1 := by
    have hscale : S.fluctuationScale n =
        (S.N n : ℝ) ^ ((q : ℝ) / 2 - 1) := by
      rw [Setting.fluctuationScale, ← Real.rpow_natCast, ha]
    rw [hscale]
    calc
      _ = (S.N n : ℝ) ^ (((q : ℝ) / 2 - 1) * 3) *
          (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1)) := by
        rw [Real.rpow_mul hN.le ((q : ℝ) / 2 - 1) (3 : ℝ), Real.rpow_ofNat]
      _ = (S.N n : ℝ) ^
          (((q : ℝ) / 2 - 1) * 3 + -3 * ((q : ℝ) / 2 - 1)) :=
        (Real.rpow_add hN _ _).symm
      _ = 1 := by ring_nf; simp
  have hrem : S.fluctuationScale n ^ 3 *
      ‖S.higherChaosRemainderLp β n‖ ^ 2 ≤ |R| := by
    calc
      _ ≤ S.fluctuationScale n ^ 3 *
          (R * (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1))) :=
        mul_le_mul_of_nonneg_left (hR β hβ n) (by positivity)
      _ = R := by rw [mul_left_comm, hpower, mul_one]
      _ ≤ |R| := le_abs_self _
  have hlead : S.fluctuationScale n ^ 3 * c n ^ 4 ≤ L ^ 4 + 1 := by
    calc
      _ ≤ (S.fluctuationScale n * c n) ^ 4 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hs)
          (show 0 ≤ S.fluctuationScale n ^ 3 * c n ^ 4 by positivity)]
      _ ≤ L ^ 4 + 1 := hn.le
  have htail := mul_le_mul_of_nonneg_left (S.Y_lt_half_le_moments β n)
    (show 0 ≤ S.fluctuationScale n ^ 3 by positivity)
  change S.fluctuationScale n ^ 3 * _ ≤
    S.fluctuationScale n ^ 3 *
      (3840 * c n ^ 4 + 16 * ‖S.higherChaosRemainderLp β n‖ ^ 2) at htail
  nlinarith
end Setting
end SYK.CLT
