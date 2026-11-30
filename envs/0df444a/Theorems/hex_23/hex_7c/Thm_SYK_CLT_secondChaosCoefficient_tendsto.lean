-- Prove2me | Theorems.hex_23.hex_7c.Thm_SYK_CLT_secondChaosCoefficient_tendsto
-- name    : SYK.CLT.secondChaosCoefficient_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:55.861117+00:00
-- url     : https://prove2.me/theorems/237cd0a6-1f34-5cce-bdd9-e0dd9426e0bb
-- title:
--   CLT: second Chaos Coefficient tendsto
-- statement:
--   The normalized coefficient `A_N/N` tends to `β ℓ_q'(β)/2`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L293-L298
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L293-L298

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty

theorem SYK.CLT.secondChaosCoefficient_tendsto {q : ℕ} {S : Setting q}
    (hFE : AnnealedInput q S) (β : ℝ) :
    Tendsto (fun n ↦ (β / 2 * deriv (fun b ↦ Real.log (S.meanZ b n)) β) /
      (S.N n : ℝ)) atTop (𝓝 (β / 2 * deriv hFE.ℓ β)) := by sorry
