-- Prove2me | Theorems.hex_2d.hex_dc.Thm_SYK_CLT_Setting_logFluctuation_eq_relative_sub_centeredError
-- name    : SYK.CLT.Setting.logFluctuation_eq_relative_sub_centeredError
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:14.883457+00:00
-- url     : https://prove2.me/theorems/2ddcd034-9ec5-5570-af61-baa27e7fd6cf
-- title:
--   Setting: log Fluctuation eq relative sub centered Error
-- statement:
--   The Setting construction uses the log Fluctuation eq relative sub centered Error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L90-L99
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L90-L99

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

theorem SYK.CLT.Setting.logFluctuation_eq_relative_sub_centeredError {q : ℕ}
    (S : Setting q) (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    S.logFluctuation β n g = S.relativeFluctuation β n g -
      S.fluctuationScale n *
        (S.logLinearError β n g -
          ∫ x, S.logLinearError β n x ∂standardGaussianMeasure (S.N n) q) := by sorry
