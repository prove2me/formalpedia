-- Prove2me | Theorems.hex_25.hex_cb.Thm_RMT_symmetric_net_tail_prefactor_le
-- name    : RMT.symmetric_net_tail_prefactor_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:28.517681+00:00
-- url     : https://prove2.me/theorems/25cb2070-dd72-53b0-bebc-1eeab033908d
-- title:
--   RMT: symmetric net tail prefactor le
-- statement:
--   The RMT construction uses the symmetric net tail prefactor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4288-L4324
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4288-L4324

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.symmetric_net_tail_prefactor_le {n : ℕ} {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) :
    2 * 17 ^ n *
        exp (-(32 * K * (√(n : ℝ) + t)) ^ 2 / (32 * K ^ 2)) ≤
      4 * exp (-(t ^ 2)) := by sorry
