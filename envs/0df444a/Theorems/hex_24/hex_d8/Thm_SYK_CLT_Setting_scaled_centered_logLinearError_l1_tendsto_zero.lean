-- Prove2me | Theorems.hex_24.hex_d8.Thm_SYK_CLT_Setting_scaled_centered_logLinearError_l1_tendsto_zero
-- name    : SYK.CLT.Setting.scaled_centered_logLinearError_l1_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:34.554224+00:00
-- url     : https://prove2.me/theorems/24d85452-2bc3-5c91-9268-fa8b302af371
-- title:
--   Setting: scaled centered log Linear Error l1 tendsto zero
-- statement:
--   The Setting construction uses the scaled centered log Linear Error l1 tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L483-L517
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L483-L517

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
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT

theorem SYK.CLT.Setting.scaled_centered_logLinearError_l1_tendsto_zero {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => ∫ g,
        ‖S.fluctuationScale n *
          (S.logLinearError β n g -
            ∫ x, S.logLinearError β n x ∂standardGaussianMeasure (S.N n) q)‖
          ∂standardGaussianMeasure (S.N n) q) atTop (𝓝 0) := by sorry
