-- Prove2me | Theorems.hex_44.hex_6d.Thm_SYK_CLT_Setting_logLinearError_integrable
-- name    : SYK.CLT.Setting.logLinearError_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:14.957521+00:00
-- url     : https://prove2.me/theorems/446db8c6-a15e-599b-8b7c-d307ff4786f4
-- title:
--   Setting: log Linear Error integrable
-- statement:
--   The Setting construction uses the log Linear Error integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L64-L70
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L64-L70

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.CLT

theorem SYK.CLT.Setting.logLinearError_integrable {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    Integrable (S.logLinearError β n)
      (standardGaussianMeasure (S.N n) q) := by sorry
