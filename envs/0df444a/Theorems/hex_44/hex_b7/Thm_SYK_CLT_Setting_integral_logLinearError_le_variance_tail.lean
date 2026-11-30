-- Prove2me | Theorems.hex_44.hex_b7.Thm_SYK_CLT_Setting_integral_logLinearError_le_variance_tail
-- name    : SYK.CLT.Setting.integral_logLinearError_le_variance_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:50.603952+00:00
-- url     : https://prove2.me/theorems/44b7c621-be4f-57fc-888b-df03041e7250
-- title:
--   Setting: integral log Linear Error le variance tail
-- statement:
--   The expected logarithmic Taylor error is bounded by the relative variance
--   and the small-partition-function tail.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L185-L226
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Asymptotics.lean#L185-L226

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

theorem SYK.CLT.Setting.integral_logLinearError_le_variance_tail {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) :
    (∫ g, S.logLinearError β n g ∂standardGaussianMeasure (S.N n) q) ≤
      2 * variance (S.Y β n) (standardGaussianMeasure (S.N n) q) +
      Real.log (S.meanZ β n) *
        (standardGaussianMeasure (S.N n) q).real
          {g | S.Y β n g < (1 / 2 : ℝ)} := by sorry
