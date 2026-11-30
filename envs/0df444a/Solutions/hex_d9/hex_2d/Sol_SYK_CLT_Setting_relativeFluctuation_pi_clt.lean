-- Prove2me | solution 1 for SYK.CLT.Setting.relativeFluctuation_pi_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:17.677741+00:00
-- url     : https://prove2.me/submissions/ecbd46da-f5c1-47f3-b050-501b04f0d3f0

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
public import Definitions.hex_5b.hex_1d.Def_SYK_CLT_Limit_RelativeCLT
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_9d.hex_a0.Thm_SYK_CLT_Setting_scaledQuadraticGaussianLp_clt
public import Theorems.hex_fa.hex_1e.Thm_SYK_CLT_Setting_scaled_YGaussianLp_ae
public import Theorems.hex_a3.hex_93.Thm_SYK_CLT_Setting_scaled_Y_decomposition
public import Theorems.hex_12.hex_a0.Thm_SYK_CLT_Setting_scaled_higherChaosRemainderLp_norm_tendsto_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_45.hex_32.Thm_SYK_Probability_varying_l2_perturb_clt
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
private theorem Setting.scaled_higherChaosRemainderLp_ae {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    (S.fluctuationScale n • S.higherChaosRemainderLp β n :
      (InteractionIndex (S.N n) q → ℝ) → ℝ) =ᵐ[
        gaussianCouplings (InteractionIndex (S.N n) q)]
      fun g => S.relativeFluctuation β n (WithLp.toLp 2 g) -
        (S.fluctuationScale n *
          (β * deriv (fun b => Real.log (S.meanZ b n)) β /
            Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ)))) *
          quadraticGaussianLp (InteractionIndex (S.N n) q) g := by
  have hdecomp := S.scaled_Y_decomposition β n
  have hY := S.scaled_YGaussianLp_ae β n
  have hYlp :
      ((S.fluctuationScale n •
        (S.YGaussianLp β n -
          Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ)) :
        Lp ℝ 2 (gaussianCouplings (InteractionIndex (S.N n) q))) :
        (InteractionIndex (S.N n) q → ℝ) → ℝ) =ᵐ[
          gaussianCouplings (InteractionIndex (S.N n) q)]
        fun g => S.relativeFluctuation β n (WithLp.toLp 2 g) := by
    have hsmul := Lp.coeFn_smul (S.fluctuationScale n)
      (S.YGaussianLp β n -
        Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ))
    have hsub := Lp.coeFn_sub (S.YGaussianLp β n)
      (Lp.const 2 (gaussianCouplings (InteractionIndex (S.N n) q)) (1 : ℝ))
    filter_upwards [hY, hsmul, hsub] with g hgY hgsmul hgsub
    rw [hgsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hgsub]
    simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using hgY
  have hfun := congrArg
    (fun f : Lp ℝ 2 (gaussianCouplings (InteractionIndex (S.N n) q)) =>
      (f : (InteractionIndex (S.N n) q → ℝ) → ℝ)) hdecomp
  rw [hfun] at hYlp
  have hsum := Lp.coeFn_add
    ((S.fluctuationScale n *
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ)))) •
      quadraticGaussianLp (InteractionIndex (S.N n) q))
    (S.fluctuationScale n • S.higherChaosRemainderLp β n)
  have hcoeff := Lp.coeFn_smul
    (S.fluctuationScale n *
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))))
    (quadraticGaussianLp (InteractionIndex (S.N n) q))
  have hrem := Lp.coeFn_smul (S.fluctuationScale n)
    (S.higherChaosRemainderLp β n)
  filter_upwards [hYlp, hsum, hcoeff, hrem] with g hgY hgSum hgCoeff hgRem
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgSum hgCoeff
  rw [hgSum, hgCoeff] at hgY
  simp only [Pi.smul_apply, smul_eq_mul] at hgRem ⊢
  rw [← hgRem]
  linarith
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
theorem _root_.solution {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq → β ≠ 0 →
      TendstoInDistribution
        (fun n (g : InteractionIndex (S.N n) q → ℝ) =>
          S.relativeFluctuation β n (WithLp.toLp 2 g))
        atTop
        (fun x : ℝ =>
          (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)) * x)
        (fun n => gaussianCouplings (InteractionIndex (S.N n) q))
        (gaussianReal 0 1) := by
  obtain ⟨βq, hβq, hrem⟩ := S.scaled_higherChaosRemainderLp_norm_tendsto_zero
  refine ⟨βq, hβq, ?_⟩
  intro β hβ hβ0
  let X (n : ℕ) (g : InteractionIndex (S.N n) q → ℝ) : ℝ :=
    (S.fluctuationScale n *
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ)))) *
      quadraticGaussianLp (InteractionIndex (S.N n) q) g
  let Y (n : ℕ) (g : InteractionIndex (S.N n) q → ℝ) : ℝ :=
    S.relativeFluctuation β n (WithLp.toLp 2 g)
  let R (n : ℕ) : Lp ℝ 2
      (gaussianCouplings (InteractionIndex (S.N n) q)) :=
    S.fluctuationScale n • S.higherChaosRemainderLp β n
  have hX : TendstoInDistribution X atTop
      (fun x : ℝ =>
        (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)) * x)
      (fun n => gaussianCouplings (InteractionIndex (S.N n) q))
      (gaussianReal 0 1) := S.scaledQuadraticGaussianLp_clt hFE β hβ0
  have hR (n : ℕ) : (R n : (InteractionIndex (S.N n) q → ℝ) → ℝ) =ᵐ[
      gaussianCouplings (InteractionIndex (S.N n) q)]
      fun g => Y n g - X n g := by
    have hraw := S.scaled_higherChaosRemainderLp_ae β n
    have hsmul := Lp.coeFn_smul (S.fluctuationScale n)
      (S.higherChaosRemainderLp β n)
    filter_upwards [hraw, hsmul] with g hg hs
    rw [hs]
    exact hg
  have hY (n : ℕ) : AEMeasurable (Y n)
      (gaussianCouplings (InteractionIndex (S.N n) q)) := by
    have hXR : AEMeasurable (fun g => X n g + R n g)
        (gaussianCouplings (InteractionIndex (S.N n) q)) :=
      (hX.forall_aemeasurable n).add ((Lp.aestronglyMeasurable (R n)).aemeasurable)
    apply hXR.congr
    filter_upwards [hR n] with g hg
    linarith
  exact varying_l2_perturb_clt
    (fun n => gaussianCouplings (InteractionIndex (S.N n) q))
    (gaussianReal 0 1) X Y
    (fun x : ℝ =>
      (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)) * x)
    hX hY R hR (hrem β hβ)
end Setting
end SYK.CLT
