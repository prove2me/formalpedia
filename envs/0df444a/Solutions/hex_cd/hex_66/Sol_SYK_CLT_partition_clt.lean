-- Prove2me | solution 1 for SYK.CLT.partition_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:17:34.957067+00:00
-- url     : https://prove2.me/submissions/3ce14dad-aa59-44c2-9df7-d2ace9220a66

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_d2.hex_2f.Def_SYK_CLT_Limit_FiniteVariancePositivity
public import Definitions.hex_4b.hex_cf.Def_SYK_CLT_Limit_StandardizedCLT
public import Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Theorems.hex_4b.hex_71.Thm_SYK_CLT_Setting_relativeFluctuation_clt
public import Theorems.hex_be.hex_1f.Thm_SYK_CLT_Setting_standardizedFluctuation_clt
public import Theorems.hex_18.hex_53.Thm_SYK_CLT_Setting_varianceZ_pos_of_ne_zero
public import Theorems.hex_b7.hex_1d.Thm_SYK_CLT_annealedFreeEnergy_tendsto
public import Theorems.hex_0d.hex_fc.Thm_SYK_CLT_limitVariance_pos_of_ne_zero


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
        0 < limitVariance q hFE.ℓ β ∧ (∀ n, 0 < S.varianceZ β n) ∧
        TendstoInDistribution (S.standardizedFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q) (gaussianReal 0 1) := by
  obtain ⟨rrel, hrrel, hrel⟩ := S.relativeFluctuation_clt hFE
  obtain ⟨rstd, hrstd, hstd⟩ := S.standardizedFluctuation_clt hFE
  refine ⟨min rrel rstd, lt_min hrrel hrstd, ?_⟩
  intro β hβ hβ0
  have hβrel : |β| < rrel := lt_of_lt_of_le hβ (min_le_left _ _)
  have hβstd : |β| < rstd :=
    lt_of_lt_of_le hβ (min_le_right _ _)
  refine ⟨annealedFreeEnergy_tendsto hFE β, hrel β hβrel hβ0, ?_⟩
  exact ⟨limitVariance_pos_of_ne_zero hFE β hβ0, S.varianceZ_pos_of_ne_zero β hβ0,
    hstd β hβstd hβ0⟩
end SYK.CLT
