-- Prove2me | solution 1 for SYK.CLT.partition_and_log_partition_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:18:09.173742+00:00
-- url     : https://prove2.me/submissions/3e8d5d15-9948-48ff-9fff-ec2b88e218cd

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_d2.hex_2f.Def_SYK_CLT_Limit_FiniteVariancePositivity
public import Definitions.hex_4b.hex_cf.Def_SYK_CLT_Limit_StandardizedCLT
public import Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Theorems.hex_cd.hex_66.Thm_SYK_CLT_partition_clt
public import Theorems.hex_ac.hex_ac.Thm_SYK_CLT_Setting_logFluctuation_clt


set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧
      ∀ β : ℝ, |β| < βq → β ≠ 0 →
        Tendsto (S.annealedFreeEnergy β) atTop (𝓝 (hFE.ℓ β)) ∧
        TendstoInDistribution (S.relativeFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q)
          (gaussianReal 0 (limitVariance q hFE.ℓ β)) ∧
        TendstoInDistribution (S.logFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q)
          (gaussianReal 0 (limitVariance q hFE.ℓ β)) ∧
        0 < limitVariance q hFE.ℓ β ∧ (∀ n, 0 < S.varianceZ β n) ∧
        TendstoInDistribution (S.standardizedFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q) (gaussianReal 0 1) := by
  obtain ⟨rpart, hrpart, hpart⟩ := partition_clt S hFE
  obtain ⟨rlog, hrlog, hlog⟩ := S.logFluctuation_clt hFE
  refine ⟨min rpart rlog, lt_min hrpart hrlog, ?_⟩
  intro β hβ hβ0
  have hβpart : |β| < rpart := lt_of_lt_of_le hβ (min_le_left _ _)
  have hβlog : |β| < rlog := lt_of_lt_of_le hβ (min_le_right _ _)
  have hp := hpart β hβpart hβ0
  exact ⟨hp.1, hp.2.1, hlog β hβlog hβ0, hp.2.2⟩
end SYK.CLT
