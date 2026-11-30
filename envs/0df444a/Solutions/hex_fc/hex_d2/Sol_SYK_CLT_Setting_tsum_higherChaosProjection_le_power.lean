-- Prove2me | solution 1 for SYK.CLT.Setting.tsum_higherChaosProjection_le_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:12:48.912837+00:00
-- url     : https://prove2.me/submissions/14cd6017-d1f0-4afb-83f4-93a809f96a47

module
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Theorems.hex_94.hex_8b.Thm_SYK_CLT_Setting_tsum_higherChaosProjection_le_exp_moment
public import Theorems.hex_f5.hex_d5.Thm_SYK_CLT_Rademacher_rademacher_encoding
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_d6.hex_63.Thm_SYK_couplingScale_sq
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
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem high_temp_parameter_bound {q : ℕ} (S : Setting q)
    (c : ℝ) (hc : 0 < c) (β : ℝ) (n : ℕ)
    (hβ : |β| < Real.sqrt (c / ((q - 1).factorial : ℝ))) :
    β ^ 2 * couplingScale (S.params n) ^ 2 ≤
      c * (S.N n : ℝ) ^ (-((q : ℝ) - 1)) := by
  have hA : (0 : ℝ) < ((q - 1).factorial : ℝ) := by positivity
  have hx : (0 : ℝ) < (S.N n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) (S.q_ge_four.trans (S.q_le_N n))
  have hβsq : β ^ 2 < c / ((q - 1).factorial : ℝ) := by
    have h := (sq_lt_sq₀ (abs_nonneg β)
      (Real.sqrt_nonneg (c / ((q - 1).factorial : ℝ)))).mpr hβ
    rwa [sq_abs, Real.sq_sqrt (div_nonneg hc.le hA.le)] at h
  have hβA : β ^ 2 * ((q - 1).factorial : ℝ) ≤ c := by
    exact (lt_div_iff₀ hA).mp hβsq |>.le
  have he : ((q : ℝ) - 1) = ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 4) S.q_ge_four)]
    simp
  calc
    β ^ 2 * couplingScale (S.params n) ^ 2 =
        β ^ 2 * (((q - 1).factorial : ℝ) / (S.N n : ℝ) ^ (q - 1)) := by
          rw [couplingScale_sq]
          rfl
    _ ≤ c / (S.N n : ℝ) ^ (q - 1) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hβA (by positivity)
    _ = c * (S.N n : ℝ) ^ (-((q : ℝ) - 1)) := by
          rw [he, Real.rpow_neg hx.le, Real.rpow_natCast]
          ring
private theorem rate_power_identity (x : ℝ) (hx : 0 < x) (q : ℕ) :
    (x ^ (-((q : ℝ) - 1))) ^ 3 * x ^ ((3 * q : ℝ) / 2) =
      x ^ (-3 * ((q : ℝ) / 2 - 1)) := by
  rw [← Real.rpow_natCast (x ^ (-((q : ℝ) - 1))) 3]
  rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1
  push_cast
  ring
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) :
    ∃ βq : ℝ, 0 < βq ∧ ∃ C : ℝ,
      ∀ β : ℝ, |β| < βq → ∀ n : ℕ,
      (∑' k : ℕ,
        ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2) ≤
        C * (S.N n : ℝ) ^ (-3 * ((q : ℝ) / 2 - 1)) := by
  obtain ⟨c, hc, C₀, hmoment⟩ :=
    Rademacher.rademacher_encoding q S.q_ge_four S.q_even
  have hfac : (0 : ℝ) < ((q - 1).factorial : ℝ) := by positivity
  refine ⟨Real.sqrt (c / ((q - 1).factorial : ℝ)),
    Real.sqrt_pos.2 (div_pos hc hfac), c ^ 3 / 6 * C₀, ?_⟩
  intro β hβ n
  let x : ℝ := S.N n
  let t : ℝ := β ^ 2 * couplingScale (S.params n) ^ 2
  let M : ℝ := Rademacher.radE (S.N n) (fun ε =>
    |Rademacher.chaos (S.N n) q ε| ^ 3 *
      Real.exp (t * |Rademacher.chaos (S.N n) q ε|))
  have hx : 0 < x := by
    dsimp [x]
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) (S.q_ge_four.trans (S.q_le_N n))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htbound : t ≤ c * x ^ (-((q : ℝ) - 1)) :=
    high_temp_parameter_bound S c hc β n hβ
  have hM : M ≤ C₀ * x ^ ((3 * q : ℝ) / 2) :=
    hmoment (S.N n) t ht htbound
  have hM0 : 0 ≤ M := by
    dsimp [M, Rademacher.radE]
    positivity
  have hCM : 0 ≤ C₀ * x ^ ((3 * q : ℝ) / 2) := hM0.trans hM
  calc
    _ ≤ t ^ 3 / 6 * M := S.tsum_higherChaosProjection_le_exp_moment β n
    _ ≤ t ^ 3 / 6 * (C₀ * x ^ ((3 * q : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ (c * x ^ (-((q : ℝ) - 1))) ^ 3 / 6 *
        (C₀ * x ^ ((3 * q : ℝ) / 2)) := by
      gcongr
    _ = _ := by
      rw [mul_pow]
      change c ^ 3 * (x ^ (-((q : ℝ) - 1))) ^ 3 / 6 *
          (C₀ * x ^ ((3 * q : ℝ) / 2)) =
        c ^ 3 / 6 * C₀ * x ^ (-3 * ((q : ℝ) / 2 - 1))
      calc
        _ = c ^ 3 / 6 * C₀ *
            ((x ^ (-((q : ℝ) - 1))) ^ 3 * x ^ ((3 * q : ℝ) / 2)) := by ring
        _ = _ := by rw [rate_power_identity x hx q]
end Setting
end SYK.CLT
