-- Prove2me | Theorems.hex_26.hex_25.Thm_RMT_two_mul_scale_le_max_of_scale_bounds
-- name    : RMT.two_mul_scale_le_max_of_scale_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:12.198419+00:00
-- url     : https://prove2.me/theorems/262530aa-d568-528d-9e75-9fe6ce09ebaf
-- title:
--   RMT: two mul scale le max of scale bounds
-- statement:
--   The RMT construction uses the two mul scale le max of scale bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3721-L3792
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L3721-L3792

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

theorem RMT.two_mul_scale_le_max_of_scale_bounds {D C k0 X Y : ℝ}
    (hD_nonneg : 0 ≤ D) (hC_nonneg : 0 ≤ C) (hk0_pos : 0 < k0)
    (hX_nonneg : 0 ≤ X) (hY_nonneg : 0 ≤ Y) (hY_le : Y ≤ X / k0)
    (hC_D : 4 * D ≤ C) (hCk0 : 1 ≤ C * k0) (hC_sq : 4 * D ≤ C ^ 2 * k0) :
    2 * D * X + 2 * D * Y * X ≤ max (C * X) ((C * X) ^ 2) := by sorry
