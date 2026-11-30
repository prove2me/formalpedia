-- Prove2me | Theorems.hex_0b.hex_16.Thm_Finset_iInf_eq_min_u0027__image_p2m_960a642c6ecc
-- name    : Finset.iInf_eq_min_u0027__image_p2m_960a642c6ecc
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:58.175816+00:00
-- url     : https://prove2.me/theorems/0b16add4-4c93-4792-b833-117afba67bb1
-- title:
--   Finset: i Inf eq min image
-- statement:
--   The source theorem `Finset.iInf_eq_min'_image` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/FiniteInf.lean#L37-L45

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed



variable {α ι : Type*} [CompleteLinearOrder α]

-- Move those next to the ciInf/ciSup versions

theorem Finset.iInf_eq_min_u0027__image_p2m_960a642c6ecc (f : ι → α) {s : Finset ι} (h : s.Nonempty)
    (h' : (s.image f).Nonempty := by simpa using h) :
    ⨅ i ∈ s, f i = (s.image f).min' h' := by sorry
