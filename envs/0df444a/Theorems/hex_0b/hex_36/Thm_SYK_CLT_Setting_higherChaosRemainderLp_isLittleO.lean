-- Prove2me | Theorems.hex_0b.hex_36.Thm_SYK_CLT_Setting_higherChaosRemainderLp_isLittleO
-- name    : SYK.CLT.Setting.higherChaosRemainderLp_isLittleO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:25.443389+00:00
-- url     : https://prove2.me/theorems/0b36ab47-4219-5e1f-a7c7-8015e5d46bfa
-- title:
--   Setting: higher Chaos Remainder Lp is Little O
-- statement:
--   The remainder norm squared is little-o of the second-chaos variance scale.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosRemainder.lean#L91-L98
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosRemainder.lean#L91-L98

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

theorem SYK.CLT.Setting.higherChaosRemainderLp_isLittleO {q : ℕ} (S : Setting q) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq →
      (fun n => ‖S.higherChaosRemainderLp β n‖ ^ 2) =o[atTop]
        (fun n => (S.N n : ℝ) ^ (2 - (q : ℝ))) := by sorry
