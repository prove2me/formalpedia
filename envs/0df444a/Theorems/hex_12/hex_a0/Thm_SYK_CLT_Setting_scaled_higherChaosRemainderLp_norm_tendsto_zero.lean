-- Prove2me | Theorems.hex_12.hex_a0.Thm_SYK_CLT_Setting_scaled_higherChaosRemainderLp_norm_tendsto_zero
-- name    : SYK.CLT.Setting.scaled_higherChaosRemainderLp_norm_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:18.651522+00:00
-- url     : https://prove2.me/theorems/12a08c88-c9c7-5523-8d73-5f8b9430b3af
-- title:
--   Setting: scaled higher Chaos Remainder Lp norm tendsto zero
-- statement:
--   At high temperature, the scaled higher-chaos remainder vanishes in `L²`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosRemainder.lean#L124-L147
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosRemainder.lean#L124-L147

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.scaled_higherChaosRemainderLp_norm_tendsto_zero {q : ℕ}
    (S : Setting q) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      Tendsto (fun n => ‖S.fluctuationScale n • S.higherChaosRemainderLp β n‖)
        atTop (𝓝 0) := by sorry
