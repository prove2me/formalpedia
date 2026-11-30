-- Prove2me | Theorems.hex_12.hex_1b.Thm_Set_Finite_lt_iInf_iff
-- name    : Set.Finite.lt_iInf_iff
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:33.969079+00:00
-- url     : https://prove2.me/theorems/121b4bbe-160b-4f58-b2f7-c66e55b58cc5
-- title:
--   Set Finite: lt i Inf iff
-- statement:
--   The source theorem `Set.Finite.lt_iInf_iff` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/FiniteInf.lean#L57-L61

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed



variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

theorem Set.Finite.lt_iInf_iff {α ι : Type*} [CompleteLinearOrder α]
    {s : Set ι} {f : ι → α} (h : s.Nonempty) (hs : s.Finite) {a : α} :
    a < ⨅ i ∈ s, f i ↔ ∀ x ∈ s, a < f x := by sorry
