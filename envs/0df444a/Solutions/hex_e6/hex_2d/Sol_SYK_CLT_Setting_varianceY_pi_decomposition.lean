-- Prove2me | solution 1 for SYK.CLT.Setting.varianceY_pi_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:05:30.262304+00:00
-- url     : https://prove2.me/submissions/112a8e19-af60-4d80-8bb9-35da8f3499a2

module
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Definitions.hex_9f.hex_b9.Def_SYK_CLT_Limit_QuadraticGaussianVariance
public import Theorems.hex_38.hex_0f.Thm_SYK_CLT_Setting_YGaussianLp_ae
public import Theorems.hex_eb.hex_42.Thm_SYK_CLT_Setting_Y_decomposition
public import Theorems.hex_96.hex_13.Thm_SYK_CLT_Setting_Y_secondChaos_eq_quadraticGaussianLp
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_88.hex_47.Thm_SYK_CLT_hermiteFactorial_single_two
public import Theorems.hex_9e.hex_39.Thm_SYK_CLT_integral_Y_pi
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_4c.hex_83.Thm_SYK_GaussianChaos_hasSum_hermiteDegreeProjection_unconditional
public import Theorems.hex_05.hex_2f.Thm_SYK_GaussianChaos_inner_hermiteDegreeProjection_eq_zero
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
private theorem inner_hermiteLp_single_two {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i j : ι) :
    ⟪hermiteLp (Pi.single i 2), hermiteLp (Pi.single j 2)⟫_ℝ =
      if i = j then 2 else 0 := by
  rw [inner_hermiteLp]
  by_cases hij : i = j
  · subst j
    simp [hermiteFactorial_single_two]
  · have hne : (Pi.single i 2 : ι → ℕ) ≠ Pi.single j 2 := by
      intro h
      have hi := congrFun h i
      simp [hij] at hi
    simp [hij, hne]
private theorem quadraticGaussianLp_norm_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] : ‖quadraticGaussianLp ι‖ ^ 2 = 1 := by
  classical
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hinner :
      ⟪(∑ i : ι, hermiteLp (Pi.single i 2) : Lp ℝ 2 (gaussianCouplings ι)),
        (∑ i : ι, hermiteLp (Pi.single i 2) : Lp ℝ 2 (gaussianCouplings ι))⟫_ℝ =
        2 * (Fintype.card ι : ℝ) := by
    rw [inner_sum]
    simp_rw [sum_inner, inner_hermiteLp_single_two]
    simp
    ring
  rw [← real_inner_self_eq_norm_sq, quadraticGaussianLp,
    real_inner_smul_left, inner_smul_right, hinner]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hcard.le]
private theorem Setting.inner_secondChaos_higherChaosRemainder_eq_zero {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) :
    ⟪hermiteDegreeProjection 2 (S.YGaussianLp β n),
      S.higherChaosRemainderLp β n⟫_ℝ = 0 := by
  let f := S.YGaussianLp β n
  let v : ℕ → Lp ℝ 2 (gaussianCouplings (InteractionIndex (S.N n) q)) :=
    fun k => hermiteDegreeProjection (k + 3) f
  have hsum : HasSum v (S.higherChaosRemainderLp β n) := by
    exact (hasSum_nat_add_iff' 3).mpr (hasSum_hermiteDegreeProjection_unconditional f)
  have hinner (k : ℕ) :
      ⟪hermiteDegreeProjection 2 f, v k⟫_ℝ = 0 := by
    exact inner_hermiteDegreeProjection_eq_zero 2 (k + 3) (by omega) f f
  have hh := hsum.mapL ((innerSL ℝ) (hermiteDegreeProjection 2 f))
  change HasSum (fun k => ⟪hermiteDegreeProjection 2 f, v k⟫_ℝ)
    ⟪hermiteDegreeProjection 2 f, S.higherChaosRemainderLp β n⟫_ℝ at hh
  simpa only [hinner, tsum_zero] using hh.tsum_eq.symm
private theorem Setting.varianceY_pi_eq_norm_sq {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    variance (fun g : InteractionIndex (S.N n) q → ℝ =>
      S.Y β n (WithLp.toLp 2 g))
      (gaussianCouplings (InteractionIndex (S.N n) q)) =
      ‖S.YGaussianLp β n -
        Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ)‖ ^ 2 := by
  let ι := InteractionIndex (S.N n) q
  let μ := gaussianCouplings ι
  have hY : MemLp (fun g : ι → ℝ => S.Y β n (WithLp.toLp 2 g)) 2 μ := by
    exact (Lp.memLp (S.YGaussianLp β n)).ae_eq (S.YGaussianLp_ae β n)
  rw [variance_eq_integral hY.aemeasurable, integral_Y_pi S β n]
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (S.YGaussianLp β n) (Lp.const 2 μ (1 : ℝ)),
    S.YGaussianLp_ae β n,
    Lp.coeFn_const (α := ι → ℝ) (μ := μ) (p := 2) (c := (1 : ℝ))]
    with g hsub hgauss hconst
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hgauss, hconst]
  simp [Real.norm_eq_abs, sq_abs]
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
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    variance (fun g : InteractionIndex (S.N n) q → ℝ =>
      S.Y β n (WithLp.toLp 2 g))
      (gaussianCouplings (InteractionIndex (S.N n) q)) =
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))) ^ 2 +
      ‖S.higherChaosRemainderLp β n‖ ^ 2 := by
  have hcard : 0 < Fintype.card (InteractionIndex (S.N n) q) := by
    simpa [InteractionIndex] using Nat.choose_pos (S.q_le_N n)
  letI : Nonempty (InteractionIndex (S.N n) q) := Fintype.card_pos_iff.mp hcard
  have heq : S.YGaussianLp β n -
      Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ) =
      hermiteDegreeProjection 2 (S.YGaussianLp β n) +
        S.higherChaosRemainderLp β n := by
    calc
      _ = (Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ) +
          hermiteDegreeProjection 2 (S.YGaussianLp β n) +
          S.higherChaosRemainderLp β n) -
          Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ) := by
            exact congrArg (fun x => x -
              Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ))
              (S.Y_decomposition β n)
      _ = _ := by abel
  rw [S.varianceY_pi_eq_norm_sq, heq]
  rw [norm_add_sq_real, S.inner_secondChaos_higherChaosRemainder_eq_zero]
  rw [S.Y_secondChaos_eq_quadraticGaussianLp]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    quadraticGaussianLp_norm_sq, mul_one]
  ring
end Setting
end SYK.CLT
