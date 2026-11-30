-- Prove2me | Theorems.hex_46.hex_63.Thm_biSup_eq_iSup_subtype_real
-- name    : biSup_eq_iSup_subtype_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:22.194135+00:00
-- url     : https://prove2.me/theorems/466317a3-29be-5cef-b3af-b554f9a2f135
-- title:
--   bi Sup eq i Sup subtype real: bi Sup eq i Sup subtype real
-- statement:
--   The biSup over s equals iSup over subtype for ℝ-valued functions with a zero.
--       Works for both bounded and unbounded cases (using Real.iSup_of_not_bddAbove).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L73-L129
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L73-L129

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
omit [PseudoMetricSpace A]

theorem biSup_eq_iSup_subtype_real {s : Set A} {f : A → ℝ}
    (hne : s.Nonempty) (hzero : ∃ t ∈ s, f t = 0) :
    ⨆ t ∈ s, f t = ⨆ (t : ↥s), f t.1 := by sorry
