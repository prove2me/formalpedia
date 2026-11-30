-- Prove2me | Theorems.hex_38.hex_70.Thm_Kyprianou_Ch08_countable_union_null
-- name    : Kyprianou.Ch08.countable_union_null
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T12:31:50.286243+00:00
-- url     : https://prove2.me/theorems/3870abd0-475e-5f20-87d9-6f0b5bc6187b
-- title:
--   Countable union of null sets is null
-- statement:
--   Let $(X,\mu)$ be a measured space, let $\iota$ be a countable type and let $(s_i)_{i\in\iota}$ be a family of $\mu$-null subsets of $X$. Then their union is again $\mu$-null: $\mu\{\bigcup_{i\in\iota} s_i\} = 0$.
--
--   This is the countable-union lemma for null sets. It is the step that lets a family of almost-everywhere statements, indexed by a countable index set, be upgraded to a single almost-everywhere statement valid for the whole family at once: the exceptional sets of the family are combined into one null set.
-- source:
--   Prove2Me platform lemma (L2 of the GOU version-uniqueness ladder); Mathlib measure_iUnion_null at Mathlib rev 0df444a360eaa60ab8c11dca51a86af692955474

import Mathlib
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Order.Archimedean.Basic
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.countable_union_null
    {α : Type} [MeasurableSpace α] {ι : Sort*} [Countable ι] (μ : Measure α)
    (s : ι → Set α) (h : ∀ i, μ (s i) = 0) : μ (⋃ i, s i) = 0 := by
  sorry
