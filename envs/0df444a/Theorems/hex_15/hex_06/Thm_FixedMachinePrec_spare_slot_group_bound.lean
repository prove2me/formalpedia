-- Prove2me | Theorems.hex_15.hex_06.Thm_FixedMachinePrec_spare_slot_group_bound
-- name    : FixedMachinePrec.spare_slot_group_bound
-- status  : Proved
-- author  : @kj
-- created : 2026-11-27T11:20:18.544215+00:00
-- url     : https://prove2.me/theorems/15061c7e-19e2-4b0b-85ab-9a3450d1e093
-- title:
--   Charge surviving groups to distinct nonspare jobs
-- statement:
--   Suppose each surviving group contains a high job of the child and is upward closed. A separator gives every such job a successor in the endpoint slot. If the groups are disjoint on the parent and one endpoint job has no old-high predecessor there, the number of surviving groups is at most $m-1$. No disjointness outside the parent is required.
-- source:
--   Auxiliary result for K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, 1 November 2026, arXiv:2611.09392v1, §7, lemma “A spare endpoint and at most $m$ entries”, charging at a strict-step child.

import Mathlib
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem spare_slot_group_bound {N g m : ℕ} (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (groups : Fin g → Finset (Fin N))
    (size : Z.card = m) (domain : Z ⊆ W) (inside : V ⊆ W)
    (survive : ∀ i, ∃ x ∈ V, x ∈ groups i ∧ x ∉ L)
    (reach : ∀ x ∈ V \ L, ∃ y ∈ Z, p x y)
    (up : ∀ i x, x ∈ groups i → ∀ y, p x y → y ∈ groups i)
    (apart : ∀ i j, i ≠ j → Disjoint (groups i ∩ W) (groups j ∩ W))
    (spare : ∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e) : g ≤ m-1 := by sorry

end FixedMachinePrec
