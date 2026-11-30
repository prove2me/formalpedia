-- Prove2me | Theorems.hex_0d.hex_fc.Thm_SYK_CLT_limitVariance_pos_of_ne_zero
-- name    : SYK.CLT.limitVariance_pos_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:20.482582+00:00
-- url     : https://prove2.me/theorems/0dfcaf4e-ef95-5e5d-990e-01f3f78f433c
-- title:
--   CLT: limit Variance pos of ne zero
-- statement:
--   Under `prop:annealed-free-energy`, the limiting variance is positive at every
--   nonzero real inverse temperature.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L307-L316
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L307-L316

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

theorem SYK.CLT.limitVariance_pos_of_ne_zero {q : ℕ} {S : Setting q}
    (hFE : AnnealedInput q S) (β : ℝ) (hβ0 : β ≠ 0) :
    0 < limitVariance q hFE.ℓ β := by sorry
