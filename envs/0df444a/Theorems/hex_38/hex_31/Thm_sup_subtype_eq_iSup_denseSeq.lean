-- Prove2me | Theorems.hex_38.hex_31.Thm_sup_subtype_eq_iSup_denseSeq
-- name    : sup_subtype_eq_iSup_denseSeq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:56:21.86707+00:00
-- url     : https://prove2.me/theorems/38312c12-f011-5694-b911-a5bcfd7226ee
-- title:
--   sup subtype eq i Sup dense Seq: sup subtype eq i Sup dense Seq
-- statement:
--   For a continuous function on a totally bounded nonempty set, the supremum equals
--       the supremum over the dense sequence.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L51-L57
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Dudley.lean#L51-L57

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

theorem sup_subtype_eq_iSup_denseSeq {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {f : A → ℝ} (hcont : Continuous (fun (t : ↥s) => f t.1)) :
    ⨆ (t : ↥s), f t.1 = ⨆ n : ℕ, f (denseSeqInTB hs hsne n).1 := by sorry
