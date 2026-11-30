-- Prove2me | Theorems.hex_0f.hex_18.Thm_sSup_eq_closure_sSup
-- name    : sSup_eq_closure_sSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:52:23.041579+00:00
-- url     : https://prove2.me/theorems/0f180604-b3bd-51a2-8b04-6f16b5df3c72
-- title:
--   s Sup eq closure s Sup: s Sup eq closure s Sup
-- statement:
--   The s Sup eq closure s Sup construction uses the s Sup eq closure s Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L26-L37
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SeparableSpaceSup.lean#L26-L37

import Mathlib.Topology.Bases
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
set_option autoImplicit false
universe u v
open TopologicalSpace

theorem sSup_eq_closure_sSup {E : Type v} [ConditionallyCompleteLattice E] [TopologicalSpace E] [OrderClosedTopology E]
  {s : Set E} (hs : s.Nonempty) (hs' : BddAbove s) :
  sSup s = sSup (closure s) := by sorry
