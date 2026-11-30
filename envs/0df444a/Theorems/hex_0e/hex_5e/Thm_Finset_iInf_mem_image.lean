-- Prove2me | Theorems.hex_0e.hex_5e.Thm_Finset_iInf_mem_image
-- name    : Finset.iInf_mem_image
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:58.839832+00:00
-- url     : https://prove2.me/theorems/0e5eab3f-a27f-5d2d-a9f2-8172fda73874
-- title:
--   Finset: i Inf mem image
-- statement:
--   The source theorem `Finset.iInf_mem_image` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/FiniteInf.lean#L47-L50

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed



variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

theorem Finset.iInf_mem_image (f : ι → α) {s : Finset ι} (h : s.Nonempty) :
    ⨅ i ∈ s, f i ∈ s.image f := by sorry
