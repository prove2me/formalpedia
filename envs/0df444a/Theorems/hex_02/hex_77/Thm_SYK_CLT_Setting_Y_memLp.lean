-- Prove2me | Theorems.hex_02.hex_77.Thm_SYK_CLT_Setting_Y_memLp
-- name    : SYK.CLT.Setting.Y_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:41.05414+00:00
-- url     : https://prove2.me/theorems/02775ee6-bb43-5772-ae79-482a9c50997e
-- title:
--   Setting: Y mem Lp
-- statement:
--   Normalization preserves the second moment.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L187-L191
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L187-L191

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
open SYK.CLT.Setting
variable {q : ℕ} (S : Setting q)

theorem SYK.CLT.Setting.Y_memLp (β : ℝ) (n : ℕ) :
    MemLp (S.Y β n) 2 (standardGaussianMeasure (S.N n) q) := by sorry
